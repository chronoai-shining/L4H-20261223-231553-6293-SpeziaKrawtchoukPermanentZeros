#!/bin/sh
set -eu
evidence=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$evidence/../.." && pwd)
deps=$LEAN_PATH
: "$deps"
replay=$(mktemp -d)
trap 'rm -r "$replay"' EXIT
cp "$root/lean/targets/proposition/Target.lean" "$replay/"
for file in CorePermanent Ryser RyserEval TriangularPermanent; do
    cp "$evidence/../order29/$file.lean" "$replay/"
done
cd "$replay"
python3 "$evidence/generate_certificate.py"
cmp SpeziaOrder32Nonzero.lean "$evidence/SpeziaOrder32Nonzero.lean"
toolchain=leanprover/lean4:v4.35.0
compile() {
    lean "+$toolchain" -j1 --trust=0 --memory=5800 -DwarningAsError=true \
        -DmaxHeartbeats=2000000 -DmaxRecDepth=9000 -o "$1.olean" "$1.lean"
}
export LEAN_PATH="$replay:$deps"
for module in Target CorePermanent Ryser RyserEval CoreBridge TriangularPermanent SpeziaOrder32Blocks; do
    compile "$module"
done
for block in Outer Inner; do
    prefix="SpeziaOrder32$block"
    compile "$prefix"Input
    for file in "$prefix"Leaves*.lean "$prefix"Sum*.lean; do
        compile "$(basename "$file" .lean)"
    done
    compile "$prefix"Exact
done
compile SpeziaOrder32Nonzero
leanchecker "+$toolchain" --fresh SpeziaOrder32Nonzero
