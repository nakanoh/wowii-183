# WOWII Conjecture 183 — Non-Residual Case & Reduction (Lean 4 / Mathlib)

Unconditional, kernel-verified Lean 4 + Mathlib (`v4.36.0`) formalization of the complete
**non-residual case** and reduction framework of
[Written on the Wall II, Conjecture 183](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
(E. DeLaVina, Conjectures of Graffiti.pc):

$$L_s(G) + b(G) \ge \Delta(G^2) + 2\operatorname{rad}(G^2)$$

## What Is Proved (0 `sorry`, 0 `native_decide`, standard axioms only)

- **Main Theorem (`conjecture183.variants.nonResidual`)**: Conjecture 183 holds for every finite connected graph $G$ ($n \ge 2$) outside the residual case ($\operatorname{rad}(G)$ odd, $\operatorname{rad}(G) \ge 3$, and $\Delta(G^2) + \operatorname{rad}(G) = n + 1$).
- **Section 1 Reduction**:
  - `dist_graphSquare_eq`: $d_{G^2}(u,v) = \lceil d_G(u,v)/2 \rceil$
  - `radius_graphSquare`: $\operatorname{rad}(G^2) = \lceil \operatorname{rad}(G)/2 \rceil$
  - `maxDegree_graphSquare_add_radius_le`: $\Delta(G^2) + \operatorname{rad}(G) \le n + 1$
  - `conjecture183_card_eq_two`: base case $n = 2$ ($K_2$)
- **Fact F1 (`Ls_add_connDomNumber_eq`)**: $L_s(G) + \gamma_c(G) = n$ for all connected graphs with $n \ge 3$.
- **Rooted DeLaViña–Waller Lemma (`rooted_lemma`, `connDomNumber_add_one_le`)**: $\gamma_c(G) + 1 \le b(G)$ (DW08 Theorem 4 / WOWII Conjecture 173).

The definitions `Ls`, `largestInducedBipartiteSubgraphSize`, `b`, and `graphSquare` match
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/WrittenOnTheWallII/GraphConjecture183.lean` and `FormalConjecturesForMathlib`) verbatim.

> **Reference & status**: Informed by the proof blueprint in B. Ardıç, `doi:10.5281/zenodo.24696228` (where the graph-theoretic lemmas were left as `sorry`; all lemmas above are proved from scratch here in Lean 4 + Mathlib `v4.36.0`). `google-deepmind/formal-conjectures` has 0 Open/Closed/Merged PRs for `GraphConjecture183` as of December 2026.

## Build & Verification

```bash
lake exe cache get
lake build
```

Verified with **0 errors, 0 `sorry`, 0 `native_decide`**, using only the standard axioms:

```
[propext, Classical.choice, Quot.sound]
```

## License

Apache-2.0 — see [LICENSE](LICENSE).
