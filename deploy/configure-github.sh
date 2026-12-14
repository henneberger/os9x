#!/usr/bin/env bash
# One-time setup with the administrator's profile after deploying both stacks.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
export AWS_PROFILE=${AWS_PROFILE:-personal} AWS_REGION=us-east-1 AWS_PAGER=
stack_output() {
  aws cloudformation describe-stacks --stack-name "$1" \
    --query "Stacks[0].Outputs[?OutputKey=='$2'].OutputValue" --output text
}
aws cloudformation deploy --stack-name os9x-github --template-file deploy/github.yml \
  --capabilities CAPABILITY_IAM --tags Project=os9x --no-fail-on-empty-changeset \
  --parameter-overrides "Bucket=$(stack_output os9x-base Bucket)" \
    "BuildRole=$(stack_output os9x-base BuildRole)" "GatewayRole=$(stack_output os9x-base GatewayRole)" \
    "Distribution=$(stack_output os9x-site Distribution)"
gh variable set OS9X_DEPLOY_ROLE --repo henneberger/os9x --body "$(stack_output os9x-github DeployRole)"
