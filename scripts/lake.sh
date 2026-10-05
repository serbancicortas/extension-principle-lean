#!/usr/bin/env bash
set -euo pipefail
export ELAN_HOME=/scratch/sc8152/elan
export MATHLIB_CACHE_DIR=/scratch/sc8152/mathlib-cache
export TMPDIR=/scratch/sc8152
export LEAN_NUM_THREADS=2
# The cache's static curl needs the server CA bundle and a compatible config.
export OPENSSL_CONF=/dev/null
export CURL_CA_BUNDLE=/etc/pki/tls/certs/ca-bundle.crt
cd /home/sc8152/extension-principle-lean
# Restrict subprocesses (including cache decompression) to two available CPUs.
exec python3 - "$@" <<'PY'
import os
import sys
os.sched_setaffinity(0, sorted(os.sched_getaffinity(0))[:2])
os.execv('/scratch/sc8152/elan/bin/lake', ['lake', *sys.argv[1:]])
PY
