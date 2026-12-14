"""Release the renderer, then point the gateway at its validated image version."""
from hashlib import sha256
from pathlib import Path

import boto3
from botocore.exceptions import ClientError, WaiterError


REGION = 'us-east-1'
cf = boto3.client('cloudformation', region_name=REGION)
storage = boto3.client('s3', region_name=REGION)
microvms = boto3.client('lambda-microvms', region_name=REGION)


def stack(name):
    try:
        return cf.describe_stacks(StackName=name)['Stacks'][0]
    except ClientError as exc:
        error = exc.response['Error']
        if error['Code'] == 'ValidationError' and 'does not exist' in error['Message']:
            return None
        raise


def outputs(deployment):
    return {out['OutputKey']: out['OutputValue'] for out in deployment['Outputs']}


def deploy(name, template, params, artifact, key, bucket):
    existing = stack(name)
    # An operator may already be deploying this revision when CI starts.
    # Wait for CloudFormation before comparing keys or uploading anything.
    if existing and existing['StackStatus'] in {'UPDATE_IN_PROGRESS', 'UPDATE_COMPLETE_CLEANUP_IN_PROGRESS'}:
        print('Waiting for the current update to', name, flush=True)
        cf.get_waiter('stack_update_complete').wait(StackName=name, WaiterConfig={'Delay': 10, 'MaxAttempts': 180})
        existing = stack(name)
    previous = {p['ParameterKey']: p['ParameterValue'] for p in (existing or {}).get('Parameters', [])}
    if key not in (previous.get('GatewayKey'), previous.get('Artifact', '').removeprefix(f's3://{bucket}/')):
        storage.upload_file(str(artifact), bucket, key)

    fields = dict(StackName=name, TemplateBody=Path(template).read_text(),
                  Parameters=[dict(ParameterKey=k, ParameterValue=v) for k, v in params.items()],
                  Tags=[dict(Key='Project', Value='os9x')])
    if existing:
        try:
            cf.update_stack(**fields)
        except ClientError as exc:
            if exc.response['Error']['Message'] != 'No updates are to be performed.':
                raise
            print(name, 'unchanged', flush=True)
            return outputs(existing)
        waiter = 'stack_update_complete'
    else:
        cf.create_stack(**fields)
        waiter = 'stack_create_complete'
    print('Waiting for', name, flush=True)
    try:
        cf.get_waiter(waiter).wait(StackName=name, WaiterConfig={'Delay': 10, 'MaxAttempts': 180})
    except WaiterError:
        for event in cf.describe_stack_events(StackName=name)['StackEvents'][:15]:
            if event['ResourceStatus'].endswith('_FAILED'):
                print(event['LogicalResourceId'], event.get('ResourceStatusReason'))
        raise
    return outputs(stack(name))


def bundle(kind):
    archive = Path('build', kind + '.zip')
    return archive, kind + '/' + sha256(archive.read_bytes()).hexdigest() + '.zip'


def main():
    base = stack('os9x-base')
    if not base:
        raise SystemExit('Create os9x-base with deploy/base.yml first. See deploy/README.md.')
    config = outputs(base)
    bucket = config['Bucket']
    versions = microvms.list_managed_microvm_image_versions(
        imageIdentifier=f'arn:aws:lambda:{REGION}:aws:microvm-image:al2023-1')['items']
    version = max(int(v['imageVersion']) for v in versions if v['status'] == 'AVAILABLE')
    renderer, image_key = bundle('renderer')
    front, web_key = bundle('gateway')
    image = deploy('os9x-renderer', 'deploy/renderer.yml', {
        'BuildRole': config['BuildRole'], 'Artifact': f's3://{bucket}/{image_key}', 'BaseVersion': str(version),
    }, renderer, image_key, bucket)
    site = deploy('os9x-site', 'build/site.yml', {
        'Bucket': bucket, 'GatewayKey': web_key, 'GatewayRole': config['GatewayRole'],
        'TableName': config['TableName'], 'Certificate': config['Certificate'],
        'Image': image['Image'], 'Version': image['Version'],
    }, front, web_key, bucket)
    print('Renderer version', image['Version'], 'served by', site['Domain'])


if __name__ == '__main__':
    main()
