# WOWII Conjecture 183 — Complete Unconditional Proof (Lean 4 / Mathlib)

Complete, unconditional, kernel-verified Lean 4 + Mathlib (`v4.36.0`) proof of
[Written on the Wall II, Conjecture 183](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
(E. DeLaVina, Conjectures of Graffiti.pc):

$$\Delta(G^2) + 2\operatorname{rad}(G^2) \le L_s(G) + b(G)$$

for **every finite simple connected graph $G$ on at least two vertices**, where:
- $L_s(G)$ is the maximum number of leaves of a spanning tree of $G$,
- $b(G)$ is the order of a largest induced bipartite subgraph of $G$, and
- $G^2$ is the graph square of $G$ (adjacent iff $1 \le d_G(u,v) \le 2$).

## Proof Overview (0 `sorry`, 0 `native_decide`, standard axioms only)

- **Main Theorem (`WrittenOnTheWallII.GraphConjecture183.conjecture183`)**:
  Unconditional proof for all finite connected nontrivial graphs (`[Fintype α] [DecidableEq α] [Nontrivial α]`).
- **Section 1 — Graph-Square Reduction**:
  - `dist_graphSquare_eq`: $d_{G^2}(u,v) = \lceil d_G(u,v)/2 \rceil$
  - `radius_graphSquare`: $\operatorname{rad}(G^2) = \lceil \operatorname{rad}(G)/2 \rceil$
  - `maxDegree_graphSquare_add_radius_le`: $\Delta(G^2) + \operatorname{rad}(G) \le n + 1$
  - `conjecture183_card_eq_two`: base case $n = 2$ ($K_2$)
- **Section 2 — Non-Residual Case (`conjecture183_nonresidual`)**:
  - Fact F1 (`Ls_add_connDomNumber_eq`): $L_s(G) + \gamma_c(G) = n$ for all connected graphs with $n \ge 3$.
  - Rooted DeLaViña–Waller Lemma (`rooted_lemma`, `connDomNumber_add_one_le`): $\gamma_c(G) + 1 \le b(G)$ (DW08 Theorem 4 / WOWII Conjecture 173).
- **Section 3 — Residual Odd Radius $r \ge 5$ (`residual_ge_four`, `conjecture183_of_radius_ne_three`)**:
  Proves $\gamma_c(G) + 2 \le b(G)$ whenever $r = \operatorname{rad}(G) \ge 4$ and $\Delta(G^2) + r = n + 1$.
- **Sections 4–6 — Final Residual Case $r = 3, \Delta(G^2) = n - 2$ (`residual_three`)**:
  - `two_removal`, `ge_two_of_isBipartite`, `claw_lemma`: resolves all bipartite graphs and all graphs containing an induced claw $K_{1,3}$.
  - `exists_induced_odd_cycle_or_done`: reduces claw-free graphs with $\operatorname{rad}(G) = 3$ to an induced odd cycle $C_L$ ($L \ge 5$) whose connected induced bipartite subgraphs have size $\le L - 1$.
  - `odd_cycle_len_ge_seven`, `cycle_nb_classify`: rules out $L = 5$ ($\operatorname{ecc}(c_0) \le 2$) and classifies every $z \notin C_L$ into Type 1 (3-arc), Type 2 (4-arc), or Type 3 (two disjoint non-adjacent 2-arcs).
  - `type2_done`, `type3_done`, `pure_type1_done`: closes all three structural classes, completing the unconditional theorem.

The definitions `Ls`, `largestInducedBipartiteSubgraphSize`, `b`, `graphSquare`, and the theorem statement `conjecture183` match
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/WrittenOnTheWallII/GraphConjecture183.lean` and `FormalConjecturesForMathlib`) verbatim.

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
