#!/bin/sh
# A fresh, pinned checkout. No C checker, Lean toolchain or saved tape needed.
set -eu
unset COQPATH
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
base=65cb41f59721de8a3bfa7d01280ccaefb61824e4
repo=https://github.com/BGGBacioiuC/busycoq.git
printf 'BusyCoq proof commit %s\n' "$base"
coqc --version
git init -q "$scratch/tree"
cd "$scratch/tree"
git fetch --quiet --no-tags --depth=1 "$repo" "$base"
git -c advice.detachedHead=false checkout -q --detach "$base"
test "$(git rev-parse HEAD)" = "$base"
cd verify
cmp "$here/SuffixReturn.v" SuffixReturn.v
cp "$here/Audit403.v" .
if command -v shasum >/dev/null 2>&1; then
  shasum -a 256 SuffixReturn.v Audit403.v
else
  sha256sum SuffixReturn.v Audit403.v
fi
echo 'Building dependencies of Individual62'
if ! (make Makefile.coq && make -f Makefile.coq -j1 Individual62.vo) >"$scratch/build.log" 2>&1; then
  cat "$scratch/build.log" >&2
  exit 1
fi
echo 'Compiling SuffixReturn.v including both finite computations'
coqc -q -Q . BusyCoq SuffixReturn.v >"$scratch/proof.log" || { cat "$scratch/proof.log"; exit 1; }
cat "$scratch/proof.log"
grep -q 'Closed under the global context' "$scratch/proof.log"
echo 'Checking all transitions, blank start, theorem type and failure cases'
coqc -q -Q . BusyCoq Audit403.v
echo 'Rechecking the audit, proof and dependencies'
coqchk -silent -bytecode-compiler yes -o -Q . BusyCoq BusyCoq.Audit403
echo 'PASS. BusyCoq proves that machine 151599 does not halt from blank.'
