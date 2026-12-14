# Deploy OS9X

CloudFront accepts plain HTTP for vintage browsers. A viewer function serves the modern browser notice and rejects unknown vintage routes. Only the public portal at `/` is cached for five minutes. Session traffic goes to a Lambda Web Function through a signed origin request.

Only a valid, nonempty `/go` can start a Lambda MicroVM. One ARM browser per release supports up to four independent contexts. It starts at 512 MiB and 0.25 vCPU, can burst to 2 GiB and 1 vCPU, suspends after 90 seconds without traffic and expires after 15 minutes idle or eight hours total. Sessions can also end on eviction. DynamoDB holds expiring session hashes, worker IDs and the launch lock. The renderer has no AWS execution role. Its separate network helper permits public IPv4 destinations on ports 80 and 443.

## Release

Push to `main` or run the deploy workflow on that branch. GitHub builds and tests before assuming the OIDC role. CloudFormation validates a new image before the gateway switches versions. The final step checks the live HTTP service. To roll back, revert the change on main and let the workflow redeploy.

For a local release use Node 24, Python 3.11+, Docker Buildx with Linux ARM64 support and AWS credentials for us-east-1. Run from the repository root.

```sh
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r deploy/requirements.txt
./deploy/redeploy-aws.sh --dry-run
AWS_PROFILE=personal ./deploy/redeploy-aws.sh --release-only
python test/live.py os9x.com
```

The dry run builds the Lean compiler and proofs, tests the request routing and generates both deployment archives without AWS credentials. Omit both flags to build and deploy in one step.

## Initial setup

The owner runs these commands once with the AWS and GitHub CLIs, an existing public Route 53 zone and the GitHub OIDC provider in IAM. Use the Python environment above.

```sh
export AWS_PROFILE=personal AWS_REGION=us-east-1
zone=$(aws route53 list-hosted-zones-by-name --dns-name os9x.com \
  --query "HostedZones[?Name=='os9x.com.' && !Config.PrivateZone].Id | [0]" --output text)
aws cloudformation deploy --stack-name os9x-base --template-file deploy/base.yml \
  --capabilities CAPABILITY_IAM --parameter-overrides "HostedZone=${zone##*/}" --tags Project=os9x
./deploy/redeploy-aws.sh
./deploy/configure-github.sh
```

The GitHub role checks the immutable repository subject and main ref. Its stack sets up access for releases. The script sets the repository variable `OS9X_DEPLOY_ROLE`. DNS and IAM changes stay with the owner.

Test the CloudFront hostname from the release output before pointing the os9x.com A alias at the distribution. For a full test use a private versioned bucket. The test creates two short-lived signed fixtures and removes their versions afterward.

```sh
bucket=$(aws cloudformation describe-stacks --stack-name os9x-base \
  --query "Stacks[0].Outputs[?OutputKey=='Bucket'].OutputValue" --output text)
python test/live.py os9x.com --fixture-bucket "$bucket"
```

## Usage and cost

Use the CloudFront distribution request count, Lambda Web Function metrics and the seven-day gateway log group `/aws/lambda/web/os9x-gateway` to compare incoming traffic with actual browser work. The gateway logs route names, statuses and timings. Use `--basic-only` for a live check that leaves the browser asleep.

The [CloudFront allowance](https://aws.amazon.com/cloudfront/faqs/) is shared across the AWS account. [Lambda pricing](https://aws.amazon.com/lambda/pricing/) includes web requests and compute, running browser resources, snapshot reads and writes and image storage. At US East ARM rates the browser baseline costs about $0.032 per running hour. Suspended browsers incur storage charges. Review old image versions after sessions drain. Browser detection can be spoofed and the limits do not cap the monthly bill.
