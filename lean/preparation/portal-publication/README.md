# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    When does the permanent of a Krawtchouk matrix vanish?

## Original statement

    For a nonnegative integer $n$, let $K_n$ be the integer matrix with rows and columns numbered from $0$ to $n-1$. Its entry in row $i$ and column $j$ is the coefficient of $x^i$ in
    $$(1+x)^{n-1-j}(1-x)^j.$$
    Use the empty matrix when $n=0$.
    
    Write $a(n)$ for its permanent, the sum over all permutations $\sigma$ of the products $\prod_{i=0}^{n-1}(K_n)_{i,\sigma(i)}$, without permutation signs. Set $a(0)=1$.
    
    Is it true for every integer $n\ge0$ that
    $$a(n)=0\quad\Longleftrightarrow\quad n\equiv 2\ \text{or}\ 3\pmod 4\ ?$$

## Source or original work

    Stefano Spezia posed the conjecture. In Open Math Agents, gblacher2 recorded the statement and TheWaler proved vanishing in the two indicated classes. TheWaler and ordinarybob give conditional reductions. Value-DD checks size four. For the family of powers of two minus four with exponent at least three, brightburrow formulated the step and chenyangsu supplied its merged proof.

## Definitions and assumptions

    The equivalence includes all four residue classes. In particular it requires nonvanishing when $4$ divides $n$ or $n-1$.
