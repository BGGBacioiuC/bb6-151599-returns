#!/bin/sh
# Run in a fresh directory, using the same upstream pin as the return program.
# The optional argument is an offline checkout of the upstream repository.
set -eu
source_dir=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
scratch=$(mktemp -d)
cleanup_403() {
    rm -r "$scratch"
}
trap cleanup_403 EXIT
cp "$source_dir"/*.lean "$source_dir"/*.py "$source_dir"/*.sh "$source_dir"/search.cpp \
   "$source_dir"/regions.txt "$source_dir"/SHA256SUMS "$source_dir"/../lean-toolchain "$scratch/"
mkdir -p "$scratch/TM"
machine='1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC'
base=https://raw.githubusercontent.com/fractal-geometry-explorer/busy-beaver-explorer/65aa9e27e6fd9b14d4f0ff4adc15b7521c5d63b0
for mod in TM/Basic TM/Fin Machine; do
    case "$mod" in
      TM/*) path="tools/lean/$mod.lean" ;;
      *) path="holdouts/$machine/lean/$mod.lean" ;;
    esac
    if [ "$#" = 1 ]; then
        cp "$1/$path" "$scratch/$mod.lean"
    else
        curl -fsSL --retry 2 "$base/$path" -o "$scratch/$mod.lean"
    fi
done
cd "$scratch"
printf 'import TM.Basic\nimport TM.Fin\n' >TM.lean
if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -c SHA256SUMS
else
    sha256sum -c SHA256SUMS
fi
python3 -B replay.py
export LEAN_PATH="$scratch" LEAN_NUM_THREADS=1
lean --version
for mod in TM/Basic TM/Fin TM Machine WBase Witness7 Witness20; do
    echo "Compiling $mod"
    lean -j1 -o "$mod.olean" "$mod.lean"
done
for mod in TM.Basic TM.Fin TM Machine WBase Witness7 Witness20; do
    echo "Rechecking $mod"
    leanchecker "$mod"
done
echo "PASS. These are constructed starting tapes. The blank-tape case is open."
