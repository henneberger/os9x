#!/usr/bin/env python3
"""Check .com domain registration records using Verisign RDAP."""

import argparse
import re
import sys
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


DEFAULT_DOMAINS = ("browse2000.com", "html2k.com", "surf2000.com")
RDAP_BASE = "https://rdap.verisign.com/com/v1/domain/"


def com_domain(value):
    domain = value.strip().lower()
    if not re.fullmatch(r"[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?\.com", domain):
        raise argparse.ArgumentTypeError(f"expected a .com domain, got {value!r}")
    return domain


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "domains", metavar="DOMAIN", nargs="*", type=com_domain,
        help=".com domains to check (defaults to the HTML2000 shortlist)",
    )
    args = parser.parse_args()

    had_error = False
    for domain in dict.fromkeys(args.domains or DEFAULT_DOMAINS):
        request = Request(RDAP_BASE + domain, headers={"Accept": "application/rdap+json"})
        try:
            with urlopen(request, timeout=10) as response:
                if response.status != 200:
                    raise ValueError(f"unexpected HTTP status {response.status}")
                print(f"{domain}\tregistered")
        except HTTPError as error:
            if error.code == 404:
                print(f"{domain}\tno registration record")
            else:
                print(f"{domain}\tlookup failed (HTTP {error.code})", file=sys.stderr)
                had_error = True
        except (URLError, TimeoutError, ValueError) as error:
            print(f"{domain}\tlookup failed ({error})", file=sys.stderr)
            had_error = True
    return int(had_error)


if __name__ == "__main__":
    sys.exit(main())
