import { createHash, randomUUID } from 'node:crypto';
import { setTimeout as delay } from 'node:timers/promises';
import { DynamoDB } from '@aws-sdk/client-dynamodb';
import { LambdaMicrovms } from '@aws-sdk/client-lambda-microvms';

const IDLE = 90;
const SESSION = 15 * 60;
const LIFETIME = 8 * 3600;
const key = cookie => 'session:' + createHash('sha256').update(cookie).digest('hex');

export function createFleet({
  region, image, version, table,
  db = new DynamoDB({ region, maxAttempts: 3 }),
  lambda = new LambdaMicrovms({ region, maxAttempts: 3 }),
  clock = () => Math.floor(Date.now() / 1000),
}) {
  // One shared Chromium process per release, with independent browser contexts
  // and the existing four-session limit. A deployment can drain the old sessions.
  const slot = 'browser:' + version;
  const connector = 'arn:aws:lambda:' + region + ':aws:network-connector:aws-network-connector:';
  const credentials = new Map();

  async function read(id) {
    const { Item } = await db.getItem({ TableName: table, Key: { id: { S: id } }, ConsistentRead: true });
    if (!Item) return null;
    return {
      id: Item.id.S, nonce: Item.nonce?.S, expires: Number(Item.expires.N),
      microvmId: Item.vm?.S,
    };
  }

  async function save(id, vm, expires, guard = {}) {
    await db.putItem({
      TableName: table,
      Item: {
        id: { S: id }, expires: { N: String(expires) },
        ...(id === slot && { nonce: { S: vm.nonce } }),
        ...(vm.microvmId && { vm: { S: vm.microvmId } }),
      },
      ...guard,
    });
  }

  async function access(microvmIdentifier) {
    try {
      // Lambda can mint a token even after termination. Check liveness and
      // use only the endpoint returned by the service, never a viewer URL.
      let current = await lambda.getMicrovm({ microvmIdentifier });
      for (let i = 0; current.state === 'SUSPENDING' && i < 16; i++) {
        await delay(300);
        current = await lambda.getMicrovm({ microvmIdentifier });
      }
      if (['TERMINATING', 'TERMINATED'].includes(current.state)) return null;
      if (!['RUNNING', 'SUSPENDED'].includes(current.state) || current.imageArn !== image) {
        throw new Error('Renderer unavailable');
      }
      const { authToken } = await lambda.createMicrovmAuthToken({
        microvmIdentifier, expirationInMinutes: 2, allowedPorts: [{ port: 8080 }],
      });
      return { endpoint: current.endpoint, token: authToken['X-aws-proxy-auth'] };
    } catch (err) {
      if (err.name === 'ResourceNotFoundException') return null;
      throw err;
    }
  }

  async function authorize(vm, resume) {
    if (!vm?.microvmId || vm.expires <= clock()) return null;
    // Share the control-plane requests for parallel images on the same page.
    // Session membership is checked via DynamoDB on every request.
    for (const [id, entry] of credentials) {
      if (entry.expires <= clock()) credentials.delete(id);
    }
    const { microvmId } = vm;
    if (!credentials.has(microvmId)) {
      credentials.set(microvmId, { promise: access(microvmId), expires: clock() + 5 });
    }
    const result = await credentials.get(microvmId).promise;
    return result && { ...result, microvmId, resume };
  }

  async function launch(previous) {
    const nonce = randomUUID();
    // Only a conditional write winner can start a browser. Recover from a
    // failed launcher after 20 seconds instead of leaving a permanent lock.
    await save(slot, { nonce }, clock() + 20, previous ? {
      ConditionExpression: 'nonce = :old',
      ExpressionAttributeValues: { ':old': { S: previous.nonce } },
    } : { ConditionExpression: 'attribute_not_exists(id)' });

    let vm = await lambda.runMicrovm({
      imageIdentifier: image, imageVersion: version, clientToken: nonce,
      ingressNetworkConnectors: [connector + 'HTTP_INGRESS'],
      egressNetworkConnectors: [connector + 'INTERNET_EGRESS'],
      idlePolicy: { maxIdleDurationSeconds: IDLE, suspendedDurationSeconds: SESSION - IDLE, autoResumeEnabled: true },
      maximumDurationInSeconds: LIFETIME, logging: { disabled: {} },
    });
    for (let i = 0; vm.state === 'PENDING' && i < 30; i++) {
      await delay(300);
      vm = await lambda.getMicrovm({ microvmIdentifier: vm.microvmId });
    }
    if (vm.state !== 'RUNNING') throw new Error('Renderer did not start');
    const expires = Math.floor(vm.startedAt.getTime() / 1000) + LIFETIME;
    await save(slot, { ...vm, nonce }, expires, {
      ConditionExpression: 'nonce = :current',
      ExpressionAttributeValues: { ':current': { S: nonce } },
    });
    return authorize({ ...vm, expires }, false);
  }

  async function connect(cookie, canStart) {
    if (cookie) {
      const existing = await authorize(await read(key(cookie)), true);
      if (existing) return existing;
    }
    if (!canStart) return null;
    for (let i = 0; i < 40; i++) {
      const previous = await read(slot);
      if (!previous || previous.expires <= clock() || previous.microvmId) {
        const current = await authorize(previous, false);
        if (current) return current;
        try {
          return await launch(previous);
        } catch (err) {
          if (err.name !== 'ConditionalCheckFailedException') throw err;
        }
      }
      await delay(300);
    }
    throw new Error('Renderer starting');
  }

  return { connect, remember: (cookie, vm) => save(key(cookie), vm, clock() + SESSION) };
}
