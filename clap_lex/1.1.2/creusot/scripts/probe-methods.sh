#!/bin/bash
# Compare selected source bodies with registry Creusot models alone.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
job=$(mktemp -d /private/tmp/clap-lex-methods.XXXXXXXX)
echo "$job"
cp Cargo.toml Cargo.lock "$job"
mkdir "$job/src"
export RELEASE="$PWD/../.work/source/src/lib.rs"
cd "$job"
for test in raw scalar number; do
  python3.11 - "$test" <<'PY'
import os,sys,pathlib
s=pathlib.Path(os.environ["RELEASE"]).read_text().splitlines(True)
def lines(lo,hi): return ''.join(s[lo-1:hi])
body='extern crate creusot_std;\nuse std::ffi::{OsStr, OsString};\n'
name=sys.argv[1]
if name=='raw':
 body+=lines(129,131)+lines(276,278)+lines(288,290)+lines(292,295)+'}\nimpl RawArgs {\n'+lines(193,213)+lines(227,231)+lines(245,260)
elif name=='scalar':
 body+=lines(288,290)+lines(292,310)+lines(374,376)+lines(385,387)+lines(392,395)
else:
 body+=lines(492,522).split('#[doc')[0]
pathlib.Path('src/lib.rs').write_text(body)
PY
  cp src/lib.rs "$test.rs"
  if cargo creusot --only coma -- --lib --locked --offline > "$test.log" 2>&1; then
    mv verif "verif-$test"
    echo "$test translated"
  else
    echo "$test failed"
  fi
  grep -E '^error|^warning|panicked at|^ *-->' "$test.log" | head -28 || true
done
