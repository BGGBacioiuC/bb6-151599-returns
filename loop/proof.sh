#!/bin/sh
# Lean 4.34.0. Optional first argument is a local checkout of the pinned project.
set -eu
cd "$(dirname "$0")"
if [ -f ../phase/SHA256SUMS ]; then
    phase=$(cd ../phase && pwd)
    rank=../rank
    signed=../signed
else
    phase=$(cd ../Phase-403 && pwd)
    rank=$phase
    signed=$phase
fi
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch/TM"
cp "$phase"/*.lean "$phase"/lean-toolchain Repeat403.lean "$scratch/"
if [ "$rank" != "$phase" ]; then cp "$rank"/*.lean "$signed"/Signed403.lean "$scratch/"; fi
machine='1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC'
base=https://raw.githubusercontent.com/fractal-geometry-explorer/busy-beaver-explorer/65aa9e27e6fd9b14d4f0ff4adc15b7521c5d63b0
for f in TM/Basic TM/Fin Machine; do
    case "$f" in
      TM/*) path="tools/lean/$f.lean" ;;
      *) path="holdouts/$machine/lean/$f.lean" ;;
    esac
    if [ "$#" = 1 ]; then
        cp "$1/$path" "$scratch/$f.lean"
    else
        curl -fsSL --retry 2 "$base/$path" -o "$scratch/$f.lean"
    fi
done
cd "$scratch"
printf 'import TM.Basic\nimport TM.Fin\n' >TM.lean
grep '\.lean$' "$phase/SHA256SUMS" > phase.sha256
if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -c phase.sha256
else
    sha256sum -c phase.sha256
fi
export LEAN_PATH="$scratch" LEAN_NUM_THREADS=1
lean --version
for mod in TM/Basic TM/Fin TM Machine Digits403 Tape403 Iterates403 Challenge403 Progress403 Rank403 Signed403 Repeat403; do
    echo "Compiling $mod"
    lean -j1 -o "$mod.olean" "$mod.lean"
done
for mod in TM.Basic TM.Fin TM Machine Digits403 Tape403 Iterates403 Challenge403 Progress403 Rank403 Signed403 Repeat403; do
    echo "Rechecking $mod"
    leanchecker "$mod"
done
echo "PASS. The return criterion holds. Its two finite inputs are checked separately in C."
