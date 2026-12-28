#!/bin/sh
# Lean 4.34.0. Optional first argument is a local checkout of the pinned project.
set -eu
source_dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
scratch=$(mktemp -d)
cleanup_phase_sources() {
    python3 -c 'import shutil,sys; shutil.rmtree(sys.argv[1])' "$scratch"
}
trap cleanup_phase_sources EXIT
rank_dir="$source_dir"
signed_dir="$source_dir"
if [ ! -f "$source_dir/Rank403.lean" ]; then
    rank_dir="$source_dir/../rank"
    signed_dir="$source_dir/../signed"
fi
for mod in Digits403 Tape403 Iterates403 Challenge403 Progress403 Rank403; do
    cp "$rank_dir/$mod.lean" "$scratch/"
done
cp "$rank_dir/rank.py" "$signed_dir/signed.py" "$signed_dir/Signed403.lean" "$scratch/"
cp "$source_dir/Loss403.lean" "$source_dir/Phase403.lean" "$source_dir/Example403.lean" "$source_dir/phase.py" "$source_dir/lean-toolchain" "$source_dir/verify.sh" "$source_dir/SHA256SUMS" "$scratch/"
mkdir -p "$scratch/TM"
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
# Import only the library modules the upstream proof actually uses.
printf 'import TM.Basic\nimport TM.Fin\n' >TM.lean
if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -c SHA256SUMS
else
    sha256sum -c SHA256SUMS
fi
export LEAN_PATH="$scratch" LEAN_NUM_THREADS=1
lean --version

for mod in TM/Basic TM/Fin TM Machine Digits403 Tape403 Iterates403 Challenge403 Progress403 Rank403 Signed403 Loss403 Phase403 Example403; do
    echo "Compiling $mod"
    lean -j1 -o "$mod.olean" "$mod.lean"
done
for mod in TM.Basic TM.Fin TM Machine Digits403 Tape403 Iterates403 Challenge403 Progress403 Rank403 Signed403 Loss403 Phase403 Example403; do
    echo "Rechecking $mod"
    leanchecker "$mod"
done
python3 -B phase.py --check
echo "PASS. The two-phase reduction and the restriction on successive losses hold. The decision remains open."
