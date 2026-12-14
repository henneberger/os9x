import http from 'node:http';
import { readFileSync } from 'node:fs';
import { createGateway } from './router.mjs';
import { createFleet } from './fleet.mjs';

const [host, port] = process.env.AWS_LAMBDA_HTTP_ENDPOINT.split(':');
const portal = JSON.parse(readFileSync(new URL('./portal.json', import.meta.url)));
const fleet = createFleet({
  region: process.env.AWS_REGION,
  image: process.env.RENDERER_IMAGE,
  version: process.env.RENDERER_VERSION,
  table: process.env.STATE_TABLE,
});
http.createServer(createGateway({ portal, fleet })).listen(Number(port), host);
