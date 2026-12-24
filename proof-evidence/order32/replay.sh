#!/bin/sh
set -eu
evidence=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$evidence/../.." && pwd)
deps=$LEAN_PATH
order=32
if [ "$#" -gt 0 ]; then
    order=$1
fi
case "$order" in
    32|33) ;;
    *) printf "%s\n" "Expected order 32 or 33." >&2; exit 2 ;;
esac
prefix="SpeziaOrder$order"
replay=$(mktemp -d)
trap 'rm -r "$replay"' EXIT
cp "$root/lean/targets/proposition/Target.lean" "$replay/"
for file in CorePermanent Ryser RyserEval TriangularPermanent; do
    cp "$evidence/../order29/$file.lean" "$replay/"
done
cd "$replay"
python3 "$evidence/generate_certificate.py" "$order"
cmp "$prefix"Nonzero.lean "$evidence/../order$order/$prefix"Nonzero.lean
toolchain=leanprover/lean4:v4.35.0
compile() {
    lean "+$toolchain" -j1 --trust=0 --memory=5800 -DwarningAsError=true \
        -DmaxHeartbeats=2000000 -DmaxRecDepth=9000 -o "$1.olean" "$1.lean"
}
export LEAN_PATH="$replay:$deps"
for module in Target CorePermanent Ryser RyserEval CoreBridge TriangularPermanent "$prefix"Blocks; do
    compile "$module"
done
for block in Outer Inner; do
    block_prefix="$prefix$block"
    compile "$block_prefix"Input
    for file in "$block_prefix"Leaves*.lean "$block_prefix"Sum*.lean; do
        compile "$(basename "$file" .lean)"
    done
    compile "$block_prefix"Exact
done
compile "$prefix"Nonzero
leanchecker "+$toolchain" --fresh "$prefix"Nonzero
