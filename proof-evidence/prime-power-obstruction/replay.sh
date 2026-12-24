#!/bin/sh
set -eu
evidence=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH= cd -- "$evidence/../.." && pwd)
deps=${LEAN_PATH:?Set LEAN_PATH to the pinned Mathlib environment}
replay=$(mktemp -d)
trap 'rm -r "$replay"' EXIT
cp "$root/lean/targets/proposition/Target.lean" "$replay/Target.lean"
cp "$evidence/../order29/TriangularPermanent.lean" "$evidence/"*.lean "$replay/"
cd "$replay"
toolchain=leanprover/lean4:v4.35.0
export LEAN_PATH="$replay:$deps"
for module in Target TriangularPermanent SpeziaReflection TensorPermanent ExpandedCoefficient \
    KrawtchoukFrobenius KrawtchoukPolynomial ModularTensorObstruction Examples; do
    lean "+$toolchain" -j1 --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
leanchecker "+$toolchain" ModularTensorObstruction
leanchecker "+$toolchain" Examples
