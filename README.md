# When does the permanent of a Krawtchouk matrix vanish?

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Which Krawtchouk matrices have zero permanent?

https://raw.githubusercontent.com/oeis/oeisdata/9b59c758280f870fb681f548fc4827e5ee2fc91c/seq/A397/A397445.seq

Paper 6b2bb0095291bc5a93a940a7 / 3 / root

SHA-256: 536e3a7192869b59b2fc9fb7b60ffe603c756de07ce0c2e29e33a7ae6d83d152

Stefano Spezia, OEIS A397445, revision fifteen, lines five and six and the third formula on line eleven, the conjecture about zeros.

%N A397445 a(n) is the permanent of the n X n Krawtchouk matrix.
%C A397445 The n X n Krawtchouk matrix M(n) is defined by M(i,j,n) = C(n-1,i-1)*hypergeom([1-i, 1-j], [1-n], 2), with 1 <= i,j <= n.
%H A397445 Wikipedia, <a href="https://en.wikipedia.org/wiki/Krawtchouk_matrices">Krawtchouk matrices</a>
%H A397445 Wolfram Function Repository, <a href="https://resources.wolframcloud.com/FunctionRepository/resources/KrawtchoukMatrix/">KrawtchoukMatrix</a>, 2023.
%F A397445 det(M(n)) = A057077(n)*A006125(n).
%F A397445 Tr(M(n)) = A077957(n-1), where Tr denotes the trace.
%F A397445 Conjecture: a(n) = 0 iff n is congruent to {2, 3} mod 4 (cf. A042964).
