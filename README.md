# Erdős 223 · Lean formalization of the corrected diameter-pair formula

[Mathematical proof](https://github.com/peilinliu66-dev/erdos-223-diameters/blob/main/diameter-all.pdf) · [Lean theorems](Solution.lean) · [Sources and credits](NOTICE.md)

Formalization extended by [peilinliu66-dev](https://github.com/peilinliu66-dev) · 26 December 2026

For $d,n\ge 2$, let $M_d(n)$ be the largest number of **unordered** pairs at distance one among $n$ distinct points in $\mathbb R^d$ of diameter exactly one. This is the extremal function in [Erdős problem 223](https://www.erdosproblems.com/223).

## Result

In the plane $M_2(2)=1$ and $M_2(n)=n$ for $n\ge 3$. In space $M_3(2)=1$, $M_3(3)=3$ and $M_3(n)=2n-2$ for $n\ge4$.

For each fixed $d\ge4$, put $p=\lfloor d/2\rfloor$ and let $t_p(n)$ count the edges in the balanced complete $p$-partite graph. There is an $N(d)$ such that for every $n\ge N(d)$,

$$
M_d(n)=
\begin{cases}
t_2(n)+\lceil n/2\rceil+\mathbf 1_{\{n\bmod4\ne3\}}, & d=4,\\
t_2(n)+n, & d=5,\\
t_p(n)+p, & d=2p\ge6,\\
\lfloor(n+1)^2/3\rfloor+\mathbf 1_{\{n\bmod 6\in\{1,2,3\}\}}, & d=7,\\
t_p(n)+\lceil n/p\rceil+p-1, & d=2p+1\ge9.
\end{cases}
$$

In particular $M_d(n)/n^2\to(p-1)/(2p)$ for $d\ge4$. The high-dimensional threshold is existential. The explicit threshold 18 in `seven_lower_of_eighteen` applies only to the construction.

## Lean

The toolchain is Lean 4.33.0. The sole direct Lake dependency is [Mathlib](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d). The proof also imports the earlier [plby/lean-proofs](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest) sources at a fixed revision through the `upstream` Git submodule. They are read from their original project without changes. Install Lean through elan, then run

```sh
git clone --recurse-submodules https://github.com/peilinliu66-dev/erdos-223-diameters-lean.git
cd erdos-223-diameters-lean
lake exe cache get
lake build Solution
```

If you cloned without submodules, run `git submodule update --init` first. GitHub source archives do not include the submodule.

The final file prints the axioms of the following declarations in namespace `Erdos223`. Each uses only `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Statement |
|---|---|
| `erdos_223_original` | The maximum is attained, the low-dimensional formulas hold, and the limit and corrected eventual equality hold in higher dimensions. |
| `erdos_223` | The exact formula for every fixed $d\ge4$ and all sufficiently large $n$. |
| `erdos_223_maximum` | An attaining configuration and the upper bound for every admissible configuration, stated together. |
| `uncorrected_formula_false` | Counterexamples to the old dimension-seven branch occur beyond every threshold. |

[Unordered.lean](DiameterPairs/Unordered.lean) proves that counting two-element subsets of diameter one agrees with counting edges in the diameter graph. The paper and Lean establish the same main results. Some intermediate arguments differ.

## Proof guide

- [Minimum](DiameterPairs/Minimum.lean) and [StableMin](DiameterPairs/StableMin.lean) reduce the odd upper bounds to dense stable partitions with a minimum degree condition.
- [FiveCover](DiameterPairs/FiveCover.lean) and [FiveCount](DiameterPairs/FiveCount.lean) handle the possibly displaced two-spheres in dimension five.
- [TripleCover](DiameterPairs/TripleCover.lean) uses [the affine rank obstruction](DiameterPairs/MixedRank.lean) and [the quadratic lift](DiameterPairs/Lift.lean) to cover every point in odd dimensions at least seven. [Weak](DiameterPairs/Weak.lean) bounds the common-axis case by adjoining an auxiliary pole.
- [SevenGeom](DiameterPairs/SevenGeom.lean), [SevenCount](DiameterPairs/SevenCount.lean) and [SevenArith](DiameterPairs/SevenArith.lean) give the sharp upper bound when the three centres differ. [SevenLower](DiameterPairs/SevenLower.lean) realizes it in every residue class.
- [Odd](DiameterPairs/Odd.lean) and [Exact](DiameterPairs/Exact.lean) assemble the bounds. Only the dimension-seven term changes from [Swanepoel's Corollary 3](https://arxiv.org/pdf/0707.0213v1#page=4).

## Prior work

The classical estimate in the original question was known. The [earlier Lean development](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos223/Exact.lean#L24-L36) proves the even cases, construction bounds and a seven-dimensional disproof. [Tyler Wildberger](https://github.com/TWildberger/erdos-223-diameter-pairs-lean/blob/d7d3f51d8c5ebb9248c207b9f006f13ee977190f/Erdos223Proofs/SevenDisproof.lean#L61-L68) recorded the corrected expression. This repository adds the missing odd-dimensional arguments and links to the earlier modules used as inputs. See [NOTICE.md](NOTICE.md) for attribution.
