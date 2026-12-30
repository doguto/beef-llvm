#!/bin/bash
# Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
# under the Apache License v2.0 with LLVM Exceptions.
# See LICENSE for license information.
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Prints current Claude usage: "<weekly %> <5-hour %> <weekly reset, epoch seconds>".
set -euo pipefail
cd "$(mktemp -d)"
claude -p 'Reply with: ok' --model haiku --strict-mcp-config --output-format stream-json --verbose </dev/null 2>/dev/null |
  python3 -c '
import json, sys
for line in sys.stdin:
    try: event = json.loads(line)
    except ValueError: continue
    w = event.get("rate_limit_info", {}).get("unifiedWindows")
    if w:
        print(round(w["seven_day"]["utilization"] * 100), round(w["five_hour"]["utilization"] * 100), w["seven_day"]["resetsAt"])
        break
else: sys.exit("usage not reported")'
