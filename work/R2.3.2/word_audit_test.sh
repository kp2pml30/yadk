#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build/word_audit
python3 word_audit.py yair/word2.mm1
rc=0
python3 word_audit.py word_audit_leak.mm1 >build/word_audit/leak.log 2>&1 || rc=$?
test "$rc" = 1
grep -F 'wordAuditLeak unfolds wW at MMB offset' build/word_audit/leak.log
