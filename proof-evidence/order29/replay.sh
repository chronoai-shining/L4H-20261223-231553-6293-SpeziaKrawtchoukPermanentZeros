#!/bin/sh
set -eu
evidence=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$evidence/../.." && pwd)
deps=${LEAN_PATH:?Set LEAN_PATH to the pinned Mathlib environment}
replay=$(mktemp -d)
trap 'rm -r "$replay"' EXIT
cp "$root/lean/targets/proposition/Target.lean" "$replay/Target.lean"
cp "$evidence"/*.lean "$replay/"
cd "$replay"
toolchain=leanprover/lean4:v4.35.0
compile() {
    lean "+$toolchain" -j1 --trust=0 -DwarningAsError=true -o "$1.olean" "$1.lean"
}
export LEAN_PATH="$replay"
compile CorePermanent
for block in Outer Middle; do
    compile Spezia"${block}"Rows
    for file in Spezia"${block}"Cert*.lean; do
        compile "${file%.lean}"
    done
    compile Spezia"${block}"Total
done
export LEAN_PATH="$replay:$deps"
compile Target
compile TriangularPermanent
compile SpeziaMod29
compile Ryser
compile RyserEval
compile Spezia29Nonzero
leanchecker "+$toolchain" Spezia29Nonzero
