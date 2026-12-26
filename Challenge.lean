/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Written on the Wall II - Conjecture 183 — Challenge

Statement-only surface for Palomar Comparator verification, matching
`google-deepmind/formal-conjectures` (`FormalConjectures/WrittenOnTheWallII/GraphConjecture183.lean`)
with shared definitions copied verbatim from `FormalConjecturesForMathlib`.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `Ls G` is the maximum number of leaves over all spanning trees of `G`. -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

/-- The square of a graph: `u` and `v` are adjacent iff `u ≠ v` and `d_G(u, v) ≤ 2`. -/
def graphSquare (G : SimpleGraph α) : SimpleGraph α where
  Adj u v := u ≠ v ∧ G.edist u v ≤ 2
  symm.symm _ _ := fun ⟨hne, hd⟩ => ⟨hne.symm, by rwa [edist_comm]⟩
  loopless.irrefl v := by simp

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture183

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

open scoped Classical in
/--
WOWII [Conjecture 183](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on at least two vertices,
$$L_s(G) + b(G) \ge \Delta(G^2) + 2\operatorname{rad}(G^2),$$
where $L_s(G)$ is the maximum number of leaves of a spanning tree, $b(G)$ is the order of a
largest induced bipartite subgraph, and $G^2$ is the square of $G$: two vertices are adjacent
in $G^2$ when their distance in $G$ is $1$ or $2$.
-/
theorem conjecture183 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    ((graphSquare G).maxDegree : ℝ) + 2 * (graphSquare G).radius.toNat ≤ Ls G + b G := by
  sorry

end WrittenOnTheWallII.GraphConjecture183
