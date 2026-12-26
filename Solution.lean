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
public import Mathlib

/-!
# Written on the Wall II - Conjecture 183 — Complete Unconditional Solution

Kernel-verified Lean 4 + Mathlib (`v4.36.0`) proofs of:
- Section 1 reduction lemmas (`dist_graphSquare_eq`, `radius_graphSquare`, `maxDegree_graphSquare_add_radius_le`, `conjecture183_card_eq_two`)
- Fact F1 (`Ls_add_connDomNumber_eq`: `Ls(G) + γ_c(G) = n` for `n ≥ 3`)
- Rooted DeLaViña–Waller Lemma (`rooted_lemma`, `connDomNumber_add_one_le`: `γ_c(G) + 1 ≤ b(G)` / WOWII 173)
- `conjecture183.variants.nonResidual`: full proof of WOWII Conjecture 183 for every finite connected graph outside the residual case.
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

section Section1

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Trivial upper bound: `Δ(G²) + 1 ≤ n` for any nontrivial finite graph. -/
theorem maxDegree_graphSquare_lt [Nontrivial α] (G : SimpleGraph α) :
    open scoped Classical in
    (graphSquare G).maxDegree + 1 ≤ Fintype.card α := by
  classical
  have hlt : (graphSquare G).maxDegree < Fintype.card α :=
    SimpleGraph.maxDegree_lt_card_verts (graphSquare G)
  omega

omit [Fintype α] [DecidableEq α] in
/-- Every edge of `G` is an edge of `G²`. -/
lemma adj_imp_graphSquare_adj (G : SimpleGraph α) {u v : α} (h : G.Adj u v) :
    (graphSquare G).Adj u v :=
  ⟨h.ne, by
    have h1 : G.edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr h
    rw [h1]; decide⟩

omit [Fintype α] [DecidableEq α] in
/-- The square of a connected graph is connected. -/
theorem graphSquare_connected (G : SimpleGraph α) (hG : G.Connected) :
    (graphSquare G).Connected := by
  have : Nonempty α := hG.nonempty
  refine ⟨fun u v => ?_⟩
  have hle : G ≤ graphSquare G := fun _ _ h => adj_imp_graphSquare_adj G h
  exact (hG u v).map (Hom.ofLE hle)

/-- `d_G(u, v) ≤ 2 * d_{G²}(u, v)`. -/
lemma edist_le_two_mul_graphSquare {G : SimpleGraph α} {u v : α} :
    G.edist u v ≤ 2 * (graphSquare G).edist u v := by
  by_cases hr : (graphSquare G).Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    rw [← hp]
    have haux : ∀ {x y : α} (q : (graphSquare G).Walk x y), G.edist x y ≤ 2 * q.length := by
      intro x y q
      induction q with
      | nil => simp
      | @cons a b c hab q ih =>
        have hstep : G.edist a b ≤ 2 := hab.2
        calc
          G.edist a c ≤ G.edist a b + G.edist b c := G.edist_triangle
          _ ≤ 2 + 2 * q.length := add_le_add hstep ih
          _ = 2 * ((Walk.cons hab q).length : ℕ∞) := by
            simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
            ring
    exact haux p
  · rw [SimpleGraph.edist_eq_top_of_not_reachable hr]
    simp

/-- Exact distance formula in `G²` for connected graphs: `d_{G²}(u,v) = (d_G(u,v) + 1) / 2`. -/
theorem dist_graphSquare_eq {G : SimpleGraph α} (hG : G.Connected) (u v : α) :
    (graphSquare G).dist u v = (G.dist u v + 1) / 2 := by
  have hsqG : (graphSquare G).Connected := graphSquare_connected G hG
  apply le_antisymm
  · obtain ⟨p, hp⟩ := (hG u v).exists_walk_length_eq_dist
    have haux : ∀ n : ℕ, ∀ {x y : α} (q : G.Walk x y), q.length = n →
        (graphSquare G).dist x y ≤ (n + 1) / 2 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro x y q hlen
        match q with
        | .nil => simp only [Walk.length_nil] at hlen; subst hlen; simp
        | .cons hab .nil =>
          simp only [Walk.length_cons, Walk.length_nil] at hlen; subst hlen
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr (adj_imp_graphSquare_adj G hab)]
        | .cons hab (.cons hbc rest) =>
          rename_i w z
          simp only [Walk.length_cons] at hlen
          have hstep : (graphSquare G).dist x z ≤ 1 := by
            by_cases heq : x = z
            · subst heq; simp
            · have hsq : (graphSquare G).Adj x z :=
                ⟨heq, by
                  calc
                    G.edist x z ≤ G.edist x w + G.edist w z := G.edist_triangle
                    _ = 1 + 1 := by
                      rw [SimpleGraph.edist_eq_one_iff_adj.mpr hab,
                          SimpleGraph.edist_eq_one_iff_adj.mpr hbc]
                    _ = 2 := by norm_num⟩
              rw [SimpleGraph.dist_eq_one_iff_adj.mpr hsq]
          have hrest : (graphSquare G).dist z y ≤ (rest.length + 1) / 2 :=
            ih rest.length (by omega) rest rfl
          have htri : (graphSquare G).dist x y ≤
              (graphSquare G).dist x z + (graphSquare G).dist z y :=
            SimpleGraph.Connected.dist_triangle hsqG
          omega
    rw [← hp]; exact haux p.length p rfl
  · have h1 := edist_le_two_mul_graphSquare (G := G) (u := u) (v := v)
    rw [← (hG u v).coe_dist_eq_edist, ← (hsqG u v).coe_dist_eq_edist] at h1
    have h2 : G.dist u v ≤ 2 * (graphSquare G).dist u v := by exact_mod_cast h1
    omega

omit [DecidableEq α] in
private lemma eccent_ne_top_of_connected {G : SimpleGraph α} (hG : G.Connected) (v : α) :
    G.eccent v ≠ ⊤ := by
  have hle : G.eccent v ≤ ((Finset.univ.sup (fun w => G.dist v w) : ℕ) : ℕ∞) := by
    change (⨆ w, G.edist v w) ≤ _
    refine iSup_le fun w => ?_
    rw [← (hG v w).coe_dist_eq_edist]
    exact_mod_cast Finset.le_sup (f := fun x => G.dist v x) (Finset.mem_univ w)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

/-- Lemma 1.1: `rad(G²) = (rad(G) + 1) / 2` for any connected graph `G`. -/
theorem radius_graphSquare {G : SimpleGraph α} (hG : G.Connected) :
    (graphSquare G).radius.toNat = (G.radius.toNat + 1) / 2 := by
  have : Nonempty α := hG.nonempty
  have hsqG : (graphSquare G).Connected := graphSquare_connected G hG
  have hecc : ∀ v : α, (graphSquare G).eccent v = (((G.eccent v).toNat + 1) / 2 : ℕ) := by
    intro v
    have hG_top : G.eccent v ≠ ⊤ := eccent_ne_top_of_connected hG v
    have hle1 : (graphSquare G).eccent v ≤ ((((G.eccent v).toNat + 1) / 2 : ℕ) : ℕ∞) := by
      change (⨆ w, (graphSquare G).edist v w) ≤ _
      refine iSup_le fun w => ?_
      rw [← (hsqG v w).coe_dist_eq_edist]
      have hw : G.dist v w ≤ (G.eccent v).toNat := by
        have := le_iSup (fun x => G.edist v x) w
        change G.edist v w ≤ G.eccent v at this
        rw [← (hG v w).coe_dist_eq_edist] at this
        simpa using ENat.toNat_le_toNat this hG_top
      have hsqd := dist_graphSquare_eq hG v w
      exact_mod_cast (by omega : (graphSquare G).dist v w ≤ ((G.eccent v).toNat + 1) / 2)
    have hle2 : ((((G.eccent v).toNat + 1) / 2 : ℕ) : ℕ∞) ≤ (graphSquare G).eccent v := by
      obtain ⟨w, hw⟩ := G.exists_edist_eq_eccent_of_finite v
      have hdw : G.dist v w = (G.eccent v).toNat := by
        rw [← hw, ← (hG v w).coe_dist_eq_edist]; simp
      have this : (graphSquare G).edist v w ≤ (graphSquare G).eccent v :=
        le_iSup (fun x => (graphSquare G).edist v x) w
      rw [← (hsqG v w).coe_dist_eq_edist, dist_graphSquare_eq hG v w, hdw] at this
      exact this
    exact le_antisymm hle1 hle2
  have hle1 : (graphSquare G).radius.toNat ≤ (G.radius.toNat + 1) / 2 := by
    obtain ⟨v, hv⟩ := G.exists_eccent_eq_radius
    have h1 : (graphSquare G).radius ≤ (graphSquare G).eccent v := SimpleGraph.radius_le_eccent
    rw [hecc v, hv] at h1
    simpa using ENat.toNat_le_toNat h1 (ENat.natCast_ne_top _)
  have hle2 : (G.radius.toNat + 1) / 2 ≤ (graphSquare G).radius.toNat := by
    obtain ⟨v, hv⟩ := (graphSquare G).exists_eccent_eq_radius
    have h1 : G.radius ≤ G.eccent v := SimpleGraph.radius_le_eccent
    have h2 : G.radius.toNat ≤ (G.eccent v).toNat :=
      ENat.toNat_le_toNat h1 (eccent_ne_top_of_connected hG v)
    have h3 : (graphSquare G).radius.toNat = ((G.eccent v).toNat + 1) / 2 := by
      rw [← hv, hecc v]; simp
    omega
  omega

omit [DecidableEq α] in
/-- Lemma 1.2: `Δ(G²) + rad(G) ≤ n + 1` for any nontrivial finite connected graph. -/
theorem maxDegree_graphSquare_add_radius_le [Nontrivial α] (G : SimpleGraph α)
    (hG : G.Connected) :
    open scoped Classical in
    (graphSquare G).maxDegree + G.radius.toNat ≤ Fintype.card α + 1 := by
  classical
  have hlt : (graphSquare G).maxDegree + 1 ≤ Fintype.card α := maxDegree_graphSquare_lt G
  by_cases hr2 : G.radius.toNat ≤ 2
  · omega
  · obtain ⟨v, hv⟩ := (graphSquare G).exists_maximal_degree_vertex
    rw [hv]
    have hrv : G.radius.toNat ≤ (G.eccent v).toNat :=
      ENat.toNat_le_toNat SimpleGraph.radius_le_eccent (eccent_ne_top_of_connected hG v)
    obtain ⟨u, hu⟩ := G.exists_edist_eq_eccent_of_finite v
    obtain ⟨p, hp⟩ := (hG v u).exists_walk_length_eq_dist
    have hp_len : G.radius.toNat ≤ p.length := by
      have : G.dist v u = (G.eccent v).toNat := by
        rw [← hu, ← (hG v u).coe_dist_eq_edist]; simp
      omega
    let farSet : Finset α := (Finset.Icc 3 G.radius.toNat).image (fun i => p.getVert i)
    have hdist_le_i : ∀ {x y : α} (q : G.Walk x y) (i : ℕ), G.dist x (q.getVert i) ≤ i := by
      intro x y q
      induction q with
      | nil => intro i; simp
      | @cons a b c hab q ih =>
        intro i
        cases i with
        | zero => simp
        | succ k =>
          simp only [Walk.getVert_cons_succ]
          have h1 : G.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hab
          have h2 := ih k
          have htri : G.dist a (q.getVert k) ≤ G.dist a b + G.dist b (q.getVert k) :=
            SimpleGraph.Connected.dist_triangle hG
          omega
    have hdist_rem : ∀ {x y : α} (q : G.Walk x y) (i : ℕ), i ≤ q.length →
        G.dist (q.getVert i) y ≤ q.length - i := by
      intro x y q
      induction q with
      | nil => intro i hi; simp at hi; subst hi; simp
      | @cons a b c hab q ih =>
        intro i hi
        cases i with
        | zero =>
          simp only [Walk.getVert_zero, Walk.length_cons, Nat.sub_zero]
          exact SimpleGraph.dist_le (Walk.cons hab q)
        | succ k =>
          simp only [Walk.getVert_cons_succ, Walk.length_cons] at hi ⊢
          have := ih k (by omega)
          omega
    have hdist_getVert : ∀ i ≤ p.length, G.dist v (p.getVert i) = i := by
      intro i hi
      have h1 := hdist_le_i p i
      have h2 := hdist_rem p i hi
      have htri : G.dist v u ≤ G.dist v (p.getVert i) + G.dist (p.getVert i) u :=
        SimpleGraph.Connected.dist_triangle hG
      omega
    have hfar_card : farSet.card = G.radius.toNat - 2 := by
      have hinj : Set.InjOn (fun i => p.getVert i) (Finset.Icc 3 G.radius.toNat : Set ℕ) := by
        intro i hi j hj hij
        simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
        have h1 := hdist_getVert i (by omega)
        have h2 := hdist_getVert j (by omega)
        dsimp only at hij; rw [hij] at h1; omega
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
      omega
    have hdisj1 : Disjoint farSet (insert v ((graphSquare G).neighborFinset v)) := by
      rw [Finset.disjoint_left]
      intro x hx hmem
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_Icc] at hi
      have hdi : G.dist v (p.getVert i) = i := hdist_getVert i (by omega)
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hmem
      rcases hmem with heq | hadj
      · rw [heq, SimpleGraph.dist_self] at hdi; omega
      · have hle2 : G.dist v (p.getVert i) ≤ 2 := by
          have := hadj.2
          rw [← (hG v (p.getVert i)).coe_dist_eq_edist] at this
          exact_mod_cast this
        omega
    have hnot_mem : v ∉ (graphSquare G).neighborFinset v := by
      simp [SimpleGraph.mem_neighborFinset]
    have htot := Finset.card_le_univ (farSet ∪ insert v ((graphSquare G).neighborFinset v))
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_insert_of_notMem hnot_mem,
      SimpleGraph.card_neighborFinset_eq_degree, hfar_card] at htot
    omega

omit [DecidableEq α] in
private lemma card_le_Ls_of_leaf_set {G : SimpleGraph α} [DecidableRel G.Adj]
    (T : Subgraph G) (hspan : T.IsSpanning) (hT : IsTree T.coe)
    (S : Finset α) (hS : ∀ v ∈ S, (T.neighborSet v).ncard = 1) :
    (S.card : ℝ) ≤ Ls G := by
  classical
  have hle_Ls : open scoped Classical in
      ((T.verts.toFinset.filter (fun v => T.degree v = 1)).card : ℝ) ≤ Ls G := by
    unfold Ls
    refine le_csSup ⟨(Fintype.card α : ℝ), ?_⟩ ⟨T, ⟨hspan, hT⟩, rfl⟩
    rintro _ ⟨T', _, rfl⟩; dsimp only; exact_mod_cast (Finset.card_le_univ _)
  have hsub : S ⊆ T.verts.toFinset.filter (fun v => T.degree v = 1) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (hspan v), ?_⟩
    have hnc : (T.neighborSet v).ncard = 1 := hS v hv
    rw [Set.ncard_eq_toFinset_card'] at hnc
    unfold Subgraph.degree; rw [← Set.toFinset_card]; convert hnc
  exact (by exact_mod_cast Finset.card_le_card hsub : (S.card : ℝ) ≤ _).trans hle_Ls

/-- Small case `n = 2` (`G = K₂`): Conjecture 183 holds (`3 ≤ 4`). -/
theorem conjecture183_card_eq_two [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) (hc : Fintype.card α = 2) :
    open scoped Classical in
    ((graphSquare G).maxDegree : ℝ) + 2 * (graphSquare G).radius.toNat ≤ Ls G + b G := by
  classical
  have hΔ : (graphSquare G).maxDegree ≤ 1 := by
    have := maxDegree_graphSquare_lt G; omega
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  have hall : ∀ w : α, w = u ∨ w = v := by
    intro w; by_contra hnot; push Not at hnot
    have h3 : ({u, v, w} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, Ne.symm hnot.1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hnot.2]), Finset.card_singleton]
    have := Finset.card_le_univ ({u, v, w} : Finset α); omega
  have h_adj : G.Adj u v := by
    obtain ⟨p⟩ := hG u v
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ huw _ =>
      have hwv : w = v := by
        rcases hall w with rfl | rfl
        · exact (huw.ne rfl).elim
        · rfl
      rwa [← hwv]
  have hr : (graphSquare G).radius.toNat ≤ 1 := by
    have hrad := radius_graphSquare hG
    have hecc_u : G.eccent u ≤ 1 := by
      change (⨆ w, G.edist u w) ≤ 1
      refine iSup_le fun w => ?_
      rcases hall w with rfl | rfl
      · simp
      · rw [SimpleGraph.edist_eq_one_iff_adj.mpr h_adj]
    have hle : G.radius.toNat ≤ 1 := by
      have := ENat.toNat_le_toNat (SimpleGraph.radius_le_eccent.trans hecc_u) (by decide)
      simpa using this
    omega
  have hLs : (2 : ℝ) ≤ Ls G := by
    let Tsub : Subgraph G := ⊤
    have hspan : Tsub.IsSpanning := fun _ => Set.mem_univ _
    have hT : IsTree Tsub.coe := by
      let iso : Tsub.coe ≃g G :=
        { toFun := Subtype.val, invFun := fun x => ⟨x, Set.mem_univ x⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
      refine iso.isTree_iff.mpr ⟨hG, fun x p hp => ?_⟩
      have hlt3 := hp.three_le_length
      have hnd : p.support.tail.Nodup := hp.support_nodup
      have hlen : p.support.tail.length = p.length := by rw [List.length_tail, p.length_support]; omega
      have hle := hnd.length_le_card
      omega
    have hnc : ∀ x ∈ ({u, v} : Finset α), (Tsub.neighborSet x).ncard = 1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]
        have hs : Tsub.neighborSet u = {v} := by
          ext w; rcases hall w with rfl | rfl
          · simp [Tsub, Subgraph.neighborSet, huv]
          · simp [Tsub, Subgraph.neighborSet, h_adj]
        rw [hs, Set.ncard_singleton]
      · rw [hx]
        have hs : Tsub.neighborSet v = {u} := by
          ext w; rcases hall w with rfl | rfl
          · simp [Tsub, Subgraph.neighborSet, h_adj.symm]
          · simp [Tsub, Subgraph.neighborSet, huv.symm]
        rw [hs, Set.ncard_singleton]
    have hpair := card_le_Ls_of_leaf_set Tsub hspan hT {u, v} hnc
    rwa [Finset.card_pair huv, Nat.cast_ofNat] at hpair
  have hb : (2 : ℝ) ≤ b G := by
    have hbip : (G.induce (Finset.univ : Finset α)).IsBipartite :=
      ⟨Coloring.mk (fun x => if x.val = u then (0 : Fin 2) else 1) (by
        intro x y hxy
        rcases hall x.val with hx | hx <;> rcases hall y.val with hy | hy
        · exact (hxy.ne (Subtype.ext (hx.trans hy.symm))).elim
        · simp [hx, hy, huv.symm]
        · simp [hx, hy, huv.symm]
        · exact (hxy.ne (Subtype.ext (hx.trans hy.symm))).elim)⟩
    unfold b largestInducedBipartiteSubgraphSize
    have hle : 2 ≤ sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n } := by
      refine le_csSup ⟨Fintype.card α, ?_⟩ ⟨Finset.univ, hbip, by simp [hc]⟩
      rintro _ ⟨s, _, rfl⟩; exact Finset.card_le_univ s
    exact_mod_cast hle
  have hΔr : ((graphSquare G).maxDegree : ℝ) ≤ 1 := by exact_mod_cast hΔ
  have hrr : ((graphSquare G).radius.toNat : ℝ) ≤ 1 := by exact_mod_cast hr
  linarith

end Section1


section Pillar1

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `D` is a connected dominating set of `G`. -/
def IsConnDomSet (G : SimpleGraph α) (D : Finset α) : Prop :=
  (G.induce (D : Set α)).Connected ∧ ∀ v : α, v ∈ D ∨ ∃ u ∈ D, G.Adj u v

/-- Connected domination number `γ_c(G)`. -/
noncomputable def connDomNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ D : Finset α, IsConnDomSet G D ∧ D.card = k }

omit [Fintype α] [DecidableEq α] in
lemma connDomNumber_le_card (G : SimpleGraph α) {D : Finset α} (hD : IsConnDomSet G D) :
    connDomNumber G ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

omit [DecidableEq α] in
/-- A connected graph on `n ≥ 3` vertices has no pair of adjacent degree-1 vertices. -/
lemma no_adj_leaves_of_card_ge_three (G : SimpleGraph α) (hG : G.Connected)
    (h3 : 3 ≤ Fintype.card α) {u v : α} (huv : G.Adj u v)
    (hu : (G.neighborSet u).ncard = 1) (hv : (G.neighborSet v).ncard = 1) : False := by
  have hu_eq : G.neighborSet u = {v} := by
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hu
    have hv_mem : v ∈ G.neighborSet u := huv
    rw [hw, Set.mem_singleton_iff] at hv_mem
    rwa [← hv_mem] at hw
  have hv_eq : G.neighborSet v = {u} := by
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hv
    have hu_mem : u ∈ G.neighborSet v := huv.symm
    rw [hw, Set.mem_singleton_iff] at hu_mem
    rwa [← hu_mem] at hw
  have hclosed : ∀ {a b : α}, (a = u ∨ a = v) → G.Adj a b → (b = u ∨ b = v) := by
    intro a b ha hab
    rcases ha with ha | ha
    · right
      have : b ∈ G.neighborSet u := ha ▸ hab
      rwa [hu_eq, Set.mem_singleton_iff] at this
    · left
      have : b ∈ G.neighborSet v := ha ▸ hab
      rwa [hv_eq, Set.mem_singleton_iff] at this
  have hwalk : ∀ {a b : α} (q : G.Walk a b), (a = u ∨ a = v) → (b = u ∨ b = v) := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih => exact fun hx => ih (hclosed hx hxy)
  have hsub : ∀ x : α, x = u ∨ x = v := fun x =>
    let ⟨p⟩ := hG u x
    hwalk p (Or.inl rfl)
  have hcard : Fintype.card α ≤ 2 := by
    classical
    have : (Finset.univ : Finset α) ⊆ {u, v} := fun x _ => by
      rcases hsub x with rfl | rfl <;> simp
    have h1 := Finset.card_le_card this
    calc
      Fintype.card α = (Finset.univ : Finset α).card := rfl
      _ ≤ ({u, v} : Finset α).card := h1
      _ ≤ 2 := Finset.card_le_two
  omega

/-- Every spanning tree `T` of a connected graph on `n ≥ 3` vertices satisfies `|L(T)| + γ_c(G) ≤ n`. -/
lemma leaves_add_connDomNumber_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (_hG : G.Connected) (h3 : 3 ≤ Fintype.card α)
    (T : Subgraph G) (hspan : T.IsSpanning) (hT : IsTree T.coe) :
    open scoped Classical in
    (T.verts.toFinset.filter (fun v => T.degree v = 1)).card + connDomNumber G ≤ Fintype.card α := by
  classical
  let L : Finset α := T.verts.toFinset.filter (fun v => T.degree v = 1)
  let D : Finset α := Finset.univ \ L
  have hD_card : L.card + D.card = Fintype.card α := by
    change L.card + (Finset.univ \ L).card = Fintype.card α
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
    rw [Finset.card_univ] at this
    omega
  have hT_adj_nc : ∀ v : α, T.degree v = (T.neighborSet v).ncard := by
    intro v
    rw [Set.ncard_eq_toFinset_card']
    unfold Subgraph.degree
    rw [← Set.toFinset_card]
  have hL_to_D : ∀ u ∈ L, ∃ w ∈ D, T.Adj u w := by
    intro u hu
    have hdeg : (T.neighborSet u).ncard = 1 := by
      rw [← hT_adj_nc u]; exact (Finset.mem_filter.mp hu).2
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hdeg
    have hadj : T.Adj u w := by
      have : w ∈ T.neighborSet u := by rw [hw]; simp
      exact this
    have hwD : w ∈ D := by
      simp only [D, Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hwL
      have hdeg_w : (T.neighborSet w).ncard = 1 := by
        rw [← hT_adj_nc w]; exact (Finset.mem_filter.mp hwL).2
      have hconn_T : T.coe.Connected := hT.connected
      have hcard_T : 3 ≤ Fintype.card T.verts := by
        have : Fintype.card T.verts = Fintype.card α := by
          refine Fintype.card_congr ?_
          exact { toFun := Subtype.val, invFun := fun x => ⟨x, hspan x⟩
                  left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        omega
      have hu_nc : (T.coe.neighborSet ⟨u, hspan u⟩).ncard = 1 := by
        have heq : Subtype.val '' (T.coe.neighborSet ⟨u, hspan u⟩) = T.neighborSet u := by
          ext x; constructor
          · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
          · intro hx; exact ⟨⟨x, hspan x⟩, hx, rfl⟩
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, heq, hdeg]
      have hw_nc : (T.coe.neighborSet ⟨w, hspan w⟩).ncard = 1 := by
        have heq : Subtype.val '' (T.coe.neighborSet ⟨w, hspan w⟩) = T.neighborSet w := by
          ext x; constructor
          · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
          · intro hx; exact ⟨⟨x, hspan x⟩, hx, rfl⟩
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, heq, hdeg_w]
      have hadj_coe : T.coe.Adj ⟨u, hspan u⟩ ⟨w, hspan w⟩ := hadj
      exact no_adj_leaves_of_card_ge_three T.coe hconn_T hcard_T hadj_coe hu_nc hw_nc
    exact ⟨w, hwD, hadj⟩
  have hD_nonempty : D.Nonempty := by
    have hcard_pos : 0 < Fintype.card α := by omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hcard_pos
    by_cases hv : v ∈ L
    · obtain ⟨w, hw, _⟩ := hL_to_D v hv; exact ⟨w, hw⟩
    · exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hD_conn : (G.induce (D : Set α)).Connected := by
    have : Nonempty (D : Set α) := hD_nonempty.to_subtype
    refine ⟨fun x y => ?_⟩
    obtain ⟨p, hp⟩ := (hT.connected ⟨x.val, hspan x.val⟩ ⟨y.val, hspan y.val⟩).exists_isPath
    -- Every internal vertex of a simple path in `T` has degree ≥ 2, hence lies in `D`.
    have hmem_D : ∀ z ∈ p.support, z.val ∈ D := by
      intro z hz
      by_cases hzx : z = ⟨x.val, hspan x.val⟩
      · subst hzx; exact x.property
      · by_cases hzy : z = ⟨y.val, hspan y.val⟩
        · subst hzy; exact y.property
        · simp only [D, Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro hzL
          have hdeg_z : (T.neighborSet z.val).ncard = 1 := by
            rw [← hT_adj_nc z.val]; exact (Finset.mem_filter.mp hzL).2
          have hsub : (T.coe.neighborSet z).Subsingleton := by
            intro a ha b hb
            obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hdeg_z
            have ha' : a.val = w := by have : a.val ∈ T.neighborSet z.val := ha; rwa [hw, Set.mem_singleton_iff] at this
            have hb' : b.val = w := by have : b.val ∈ T.neighborSet z.val := hb; rwa [hw, Set.mem_singleton_iff] at this
            exact Subtype.ext (ha'.trans hb'.symm)
          exact hp.isTrail.notMem_support_of_subsingleton_neighborSet hzx hzy hsub hz
    have hwalk : ∀ {a b : T.verts} (q : T.coe.Walk a b)
        (hq : ∀ z ∈ q.support, z.val ∈ D),
        (G.induce (D : Set α)).Reachable ⟨a.val, hq a q.start_mem_support⟩
          ⟨b.val, hq b q.end_mem_support⟩ := by
      intro a b q
      induction q with
      | nil => intro _; exact Reachable.refl _
      | @cons a₁ b₁ c₁ h1 q ih =>
        intro hq
        have hq' : ∀ z ∈ q.support, z.val ∈ D := fun z hz => hq z (List.mem_cons_of_mem _ hz)
        have hstep : (G.induce (D : Set α)).Adj
            ⟨a₁.val, hq a₁ (List.mem_cons_self ..)⟩
            ⟨b₁.val, hq' b₁ q.start_mem_support⟩ := T.adj_sub h1
        exact hstep.reachable.trans (ih hq')
    exact hwalk p hmem_D
  have hD_dom : ∀ v : α, v ∈ D ∨ ∃ u ∈ D, G.Adj u v := by
    intro v
    by_cases hv : v ∈ L
    · obtain ⟨w, hw, hadj⟩ := hL_to_D v hv
      exact Or.inr ⟨w, hw, (T.adj_sub hadj).symm⟩
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
  have hγ : connDomNumber G ≤ D.card := connDomNumber_le_card G ⟨hD_conn, hD_dom⟩
  change L.card + connDomNumber G ≤ Fintype.card α
  omega


omit [DecidableEq α] in
private lemma card_le_Ls_of_leaf_set_p1 {G : SimpleGraph α} [DecidableRel G.Adj]
    (T : Subgraph G) (hspan : T.IsSpanning) (hT : IsTree T.coe)
    (S : Finset α) (hS : ∀ v ∈ S, (T.neighborSet v).ncard = 1) :
    (S.card : ℝ) ≤ Ls G := by
  classical
  have hle_Ls : open scoped Classical in
      ((T.verts.toFinset.filter (fun v => T.degree v = 1)).card : ℝ) ≤ Ls G := by
    unfold Ls
    refine le_csSup ⟨(Fintype.card α : ℝ), ?_⟩ ⟨T, ⟨hspan, hT⟩, rfl⟩
    rintro _ ⟨T', _, rfl⟩; dsimp only; exact_mod_cast (Finset.card_le_univ _)
  have hsub : S ⊆ T.verts.toFinset.filter (fun v => T.degree v = 1) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (hspan v), ?_⟩
    have hnc : (T.neighborSet v).ncard = 1 := hS v hv
    rw [Set.ncard_eq_toFinset_card'] at hnc
    unfold Subgraph.degree; rw [← Set.toFinset_card]; convert hnc
  exact (by exact_mod_cast Finset.card_le_card hsub : (S.card : ℝ) ≤ _).trans hle_Ls

/-- Reverse direction of Fact F1: `n - γ_c(G) ≤ Ls(G)` for every connected graph on `n ≥ 1` vertices. -/
lemma sub_connDomNumber_le_Ls (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) :
    ((Fintype.card α - connDomNumber G : ℕ) : ℝ) ≤ Ls G := by
  classical
  have : Nonempty α := hG.nonempty
  have hS_ne : { k | ∃ D : Finset α, IsConnDomSet G D ∧ D.card = k }.Nonempty := by
    refine ⟨Fintype.card α, Finset.univ, ⟨?_, fun v => Or.inl (Finset.mem_univ v)⟩, Finset.card_univ⟩
    haveI : Nonempty ((Finset.univ : Finset α) : Set α) := ⟨⟨Classical.choice ‹Nonempty α›, by simp⟩⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hG x.val y.val
    have hmap : ∀ {a b : α} (q : G.Walk a b),
        (G.induce ((Finset.univ : Finset α) : Set α)).Reachable ⟨a, by simp⟩ ⟨b, by simp⟩ := by
      intro a b q
      induction q with
      | nil => exact Reachable.refl _
      | @cons a₁ b₁ c₁ h1 _ ih =>
        exact (show (G.induce ((Finset.univ : Finset α) : Set α)).Adj ⟨a₁, by simp⟩ ⟨b₁, by simp⟩ from h1).reachable.trans ih
    exact hmap p
  obtain ⟨D, hD, hD_card⟩ := Nat.sInf_mem hS_ne
  change D.card = connDomNumber G at hD_card
  obtain ⟨TD, hTD_le, hTD_tree⟩ := hD.1.exists_isTree_le
  -- Choose one neighbor in `D` for each vertex outside `D`.
  let parent : ∀ v : α, v ∉ D → D := fun v hv =>
    let hex : ∃ u ∈ D, G.Adj u v := (hD.2 v).resolve_left hv
    ⟨hex.choose, hex.choose_spec.1⟩
  have hparent_adj : ∀ (v : α) (hv : v ∉ D), G.Adj (parent v hv).val v := fun v hv =>
    ((hD.2 v).resolve_left hv).choose_spec.2
  let T : Subgraph G :=
    { verts := Set.univ
      Adj := fun x y =>
        (∃ (hx : x ∈ D) (hy : y ∈ D), TD.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
        (∃ hx : x ∉ D, y = (parent x hx).val) ∨
        (∃ hy : y ∉ D, x = (parent y hy).val)
      adj_sub := by
        rintro x y (⟨hx, hy, hadj⟩ | ⟨hx, rfl⟩ | ⟨hy, rfl⟩)
        · exact hTD_le hadj
        · exact (hparent_adj x hx).symm
        · exact hparent_adj y hy
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨by
        rintro x y (⟨hx, hy, hadj⟩ | ⟨hx, rfl⟩ | ⟨hy, rfl⟩)
        · exact Or.inl ⟨hy, hx, hadj.symm⟩
        · exact Or.inr (Or.inr ⟨hx, rfl⟩)
        · exact Or.inr (Or.inl ⟨hy, rfl⟩)⟩ }
  have hspan : T.IsSpanning := fun _ => Set.mem_univ _
  have hT_out_nb : ∀ (x : α) (hx : x ∉ D), T.neighborSet x = {(parent x hx).val} := by
    intro x hx
    ext y
    simp only [Subgraph.neighborSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, T]
    constructor
    · rintro (⟨hxD, _, _⟩ | ⟨hx', hy⟩ | ⟨hy, hx_eq⟩)
      · exact (hx hxD).elim
      · exact hy
      · exact (hx (hx_eq ▸ (parent y hy).property)).elim
    · rintro rfl; exact Or.inr (Or.inl ⟨hx, rfl⟩)
  have hT_conn : T.coe.Connected := by
    have : Nonempty T.verts := ⟨⟨(Classical.choice ‹Nonempty α›), Set.mem_univ _⟩⟩
    have hD_reach : ∀ (a b : D),
        T.coe.Reachable ⟨a.val, Set.mem_univ _⟩ ⟨b.val, Set.mem_univ _⟩ := by
      intro a b
      obtain ⟨p⟩ := hTD_tree.connected a b
      induction p with
      | nil => exact Reachable.refl _
      | @cons a₁ b₁ c₁ h1 _ ih =>
        have hstep : T.coe.Adj ⟨a₁.val, Set.mem_univ _⟩ ⟨b₁.val, Set.mem_univ _⟩ :=
          Or.inl ⟨a₁.property, b₁.property, h1⟩
        exact hstep.reachable.trans ih
    have hto_D : ∀ x : T.verts,
        ∃ d : D, T.coe.Reachable x ⟨d.val, Set.mem_univ _⟩ := by
      intro x
      by_cases hx : x.val ∈ D
      · exact ⟨⟨x.val, hx⟩, Reachable.refl _⟩
      · refine ⟨parent x.val hx, ?_⟩
        exact (show T.coe.Adj x ⟨(parent x.val hx).val, Set.mem_univ _⟩ from
          Or.inr (Or.inl ⟨hx, rfl⟩)).reachable
    refine ⟨fun x y => ?_⟩
    obtain ⟨dx, hdx⟩ := hto_D x
    obtain ⟨dy, hdy⟩ := hto_D y
    exact hdx.trans ((hD_reach dx dy).trans hdy.symm)
  have hT_acyc : T.coe.IsAcyclic := by
    intro v p hp
    -- No vertex outside `D` can lie in a cycle because its neighborhood in `T` is a singleton.
    have hall_D : ∀ z ∈ p.support, z.val ∈ D := by
      intro z hz
      by_contra hzD
      have hsub : (T.coe.neighborSet z).Subsingleton := by
        intro a ha b hb
        have ha' : a.val ∈ T.neighborSet z.val := ha
        have hb' : b.val ∈ T.neighborSet z.val := hb
        rw [hT_out_nb z.val hzD, Set.mem_singleton_iff] at ha' hb'
        exact Subtype.ext (ha'.trans hb'.symm)
      by_cases hzv : z = v
      · subst hzv
        exact hp.snd_ne_penultimate (hsub (p.adj_snd hp.not_nil) (p.adj_penultimate hp.not_nil).symm)
      · exact hp.isTrail.notMem_support_of_subsingleton_neighborSet hzv hzv hsub hz
    -- Restrict the cycle `p` to a cycle in `TD` by proving the cycle property directly on induction.
    let f : D → T.verts := fun d => ⟨d.val, Set.mem_univ _⟩
    have hlift : ∀ {a b : T.verts} (q : T.coe.Walk a b) (hq : ∀ z ∈ q.support, z.val ∈ D),
        ∃ qD : TD.Walk ⟨a.val, hq a q.start_mem_support⟩ ⟨b.val, hq b q.end_mem_support⟩,
          qD.support.map f = q.support ∧ qD.edges.map (Sym2.map f) = q.edges := by
      intro a b q
      induction q with
      | nil => intro _; exact ⟨Walk.nil, rfl, rfl⟩
      | @cons a₁ b₁ c₁ h1 q ih =>
        intro hq
        have hq' : ∀ z ∈ q.support, z.val ∈ D := fun z hz => hq z (List.mem_cons_of_mem _ hz)
        obtain ⟨qD, hsupp, hedges⟩ := ih hq'
        have haD : a₁.val ∈ D := hq a₁ (List.mem_cons_self ..)
        have hbD : b₁.val ∈ D := hq' b₁ q.start_mem_support
        have hadj_TD : TD.Adj ⟨a₁.val, haD⟩ ⟨b₁.val, hbD⟩ := by
          rcases h1 with ⟨_, _, hTD⟩ | ⟨hnot, _⟩ | ⟨hnot, _⟩
          · exact hTD
          · exact (hnot haD).elim
          · exact (hnot hbD).elim
        refine ⟨Walk.cons hadj_TD qD, ?_, ?_⟩
        · simp [hsupp, f]
        · simp [hedges, f]
    obtain ⟨qD, hsupp_eq, hedges_eq⟩ := hlift p hall_D
    have hqD_cycle : qD.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · exact List.Nodup.of_map (Sym2.map f) (by rw [hedges_eq]; exact hp.edges_nodup)
      · intro hnil; have hlen := hp.three_le_length
        have h1 : p.support.length = 1 := by rw [← hsupp_eq, hnil]; rfl
        have h2 := p.length_support; omega
      · have hnd : (qD.support.tail.map f).Nodup := by
          rw [List.map_tail, hsupp_eq]; exact hp.support_nodup
        exact List.Nodup.of_map f hnd
    exact hTD_tree.isAcyclic qD hqD_cycle
  have hT_tree : IsTree T.coe := ⟨hT_conn, hT_acyc⟩
  have hcard_sdiff : (Finset.univ \ D).card = Fintype.card α - connDomNumber G := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
    rw [Finset.card_univ, hD_card] at this
    omega
  rw [← hcard_sdiff]
  exact card_le_Ls_of_leaf_set_p1 T hspan hT_tree (Finset.univ \ D) fun x hx => by
    rw [hT_out_nb x (Finset.mem_sdiff.mp hx).2, Set.ncard_singleton]

/-- Fact F1 (exact identity): `Ls(G) + γ_c(G) = n` for every connected graph on `n ≥ 3` vertices. -/
theorem Ls_add_connDomNumber_eq (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) (h3 : 3 ≤ Fintype.card α) :
    Ls G + (connDomNumber G : ℝ) = (Fintype.card α : ℝ) := by
  classical
  have hγ_le : connDomNumber G ≤ Fintype.card α := by
    have hD_univ : IsConnDomSet G Finset.univ := by
      have : Nonempty α := hG.nonempty
      have : Nonempty ((Finset.univ : Finset α) : Set α) := ⟨⟨Classical.choice ‹Nonempty α›, by simp⟩⟩
      refine ⟨⟨fun x y => ?_⟩, fun v => Or.inl (Finset.mem_univ v)⟩
      obtain ⟨p⟩ := hG x.val y.val
      have hmap : ∀ {a b : α} (q : G.Walk a b),
          (G.induce ((Finset.univ : Finset α) : Set α)).Reachable ⟨a, by simp⟩ ⟨b, by simp⟩ := by
        intro a b q
        induction q with
        | nil => exact Reachable.refl _
        | @cons a₁ b₁ c₁ h1 _ ih =>
          exact (show (G.induce ((Finset.univ : Finset α) : Set α)).Adj ⟨a₁, by simp⟩ ⟨b₁, by simp⟩ from h1).reachable.trans ih
      exact hmap p
    have := connDomNumber_le_card G hD_univ
    rwa [Finset.card_univ] at this
  apply le_antisymm
  · have hsup : Ls G ≤ (Fintype.card α : ℝ) - (connDomNumber G : ℝ) := by
      unfold Ls
      apply csSup_le
      · obtain ⟨T, hT_le, hT_tree⟩ := hG.exists_isTree_le
        let Tsub : Subgraph G :=
          { verts := Set.univ, Adj := T.Adj, adj_sub := fun h => hT_le h,
            edge_vert := fun _ => Set.mem_univ _, symm := T.symm }
        let iso : Tsub.coe ≃g T :=
          { toFun := Subtype.val, invFun := fun x => ⟨x, Set.mem_univ x⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
        exact ⟨_, Tsub, ⟨fun _ => Set.mem_univ _, iso.isTree_iff.mpr hT_tree⟩, rfl⟩
      · rintro _ ⟨T, ⟨hspan, hT⟩, rfl⟩
        have h := leaves_add_connDomNumber_le G hG h3 T hspan hT
        have h_r : ((T.verts.toFinset.filter (fun v => T.degree v = 1)).card : ℝ) +
            (connDomNumber G : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast h
        linarith
    linarith
  · have hlow := sub_connDomNumber_le_Ls G hG
    rw [Nat.cast_sub hγ_le] at hlow
    linarith

end Pillar1


section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
lemma card_le_largestBip (G : SimpleGraph α) (s : Finset α)
    (hs : (G.induce (s : Set α)).IsBipartite) :
    s.card ≤ largestInducedBipartiteSubgraphSize G := by
  unfold largestInducedBipartiteSubgraphSize
  refine le_csSup ⟨Fintype.card α, ?_⟩ ⟨s, hs, rfl⟩
  rintro _ ⟨t, _, rfl⟩
  exact Finset.card_le_univ t

omit [DecidableEq α] in
lemma exists_largestBip (G : SimpleGraph α) :
    ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧
      s.card = largestInducedBipartiteSubgraphSize G := by
  unfold largestInducedBipartiteSubgraphSize
  have hne : { n | ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧ s.card = n }.Nonempty := by
    refine ⟨0, ∅, ⟨Coloring.mk (fun v => False.elim (Finset.notMem_empty _ v.property))
      (fun {u} => False.elim (Finset.notMem_empty _ u.property))⟩, rfl⟩
  have hbdd : BddAbove { n | ∃ s : Finset α, (G.induce (s : Set α)).IsBipartite ∧ s.card = n } :=
    ⟨Fintype.card α, by rintro _ ⟨s, _, rfl⟩; exact Finset.card_le_univ s⟩
  exact Nat.sSup_mem hne hbdd

/-- A nontrivial finite tree has at least two distinct leaves. -/
lemma tree_exists_two_leaves {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (T : SimpleGraph V) (hT : T.IsTree) :
    ∃ l₁ l₂ : V, l₁ ≠ l₂ ∧ (T.neighborSet l₁).ncard = 1 ∧ (T.neighborSet l₂).ncard = 1 := by
  classical
  have hsum : ∑ v : V, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  have hedge : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hpos : ∀ v : V, 1 ≤ T.degree v := by
    intro v
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := hT.connected v w
    cases p with
    | nil => exact (hw rfl).elim
    | @cons _ z _ h _ =>
      have : z ∈ T.neighborFinset v := (T.mem_neighborFinset v z).mpr h
      exact Finset.card_pos.mpr ⟨z, this⟩
  let L : Finset V := Finset.univ.filter fun v => T.degree v = 1
  have hL_ge2 : 2 ≤ L.card := by
    have hge2 : ∀ v ∈ Finset.univ \ L, 2 ≤ T.degree v := by
      intro v hv
      have hne1 : T.degree v ≠ 1 := by
        simpa [L] using (Finset.mem_sdiff.mp hv).2
      have := hpos v; omega
    have hsum1 : ∑ v ∈ L, T.degree v = L.card := by
      calc
        ∑ v ∈ L, T.degree v = ∑ _v ∈ L, 1 :=
          Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = L.card := by simp
    have hsum2 : 2 * (Finset.univ \ L).card ≤ ∑ v ∈ Finset.univ \ L, T.degree v := by
      calc
        2 * (Finset.univ \ L).card = ∑ _v ∈ Finset.univ \ L, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ Finset.univ \ L, T.degree v := Finset.sum_le_sum hge2
    have hsplit : ∑ v ∈ L, T.degree v + ∑ v ∈ Finset.univ \ L, T.degree v = ∑ v : V, T.degree v := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      have : L ∪ (Finset.univ \ L) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ L)
      rw [this]
    have hcs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
    rw [Finset.card_univ] at hcs
    omega
  obtain ⟨l₁, hl₁, l₂, hl₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
  refine ⟨l₁, l₂, hne, ?_, ?_⟩
  · rw [← T.coe_neighborFinset l₁, Set.ncard_coe_finset, T.card_neighborFinset_eq_degree]
    exact (Finset.mem_filter.mp hl₁).2
  · rw [← T.coe_neighborFinset l₂, Set.ncard_coe_finset, T.card_neighborFinset_eq_degree]
    exact (Finset.mem_filter.mp hl₂).2

/-- Removing a degree-1 vertex `l` from a connected graph `H` keeps `H[V \ {l}]` connected. -/
lemma connected_erase_leaf {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (H : SimpleGraph V) (hH : H.Connected) (l : V) (hl : (H.neighborSet l).ncard = 1) :
    (H.induce ({l}ᶜ : Set V)).Connected := by
  have : Nonempty ({l}ᶜ : Set V) := by
    obtain ⟨w, hw⟩ := exists_ne l
    exact ⟨⟨w, by simpa using hw⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨p, hp⟩ := (hH x.val y.val).exists_isPath
  have hmem : ∀ z ∈ p.support, z ≠ l := by
    intro z hz hzl
    rw [hzl] at hz
    have hsub : (H.neighborSet l).Subsingleton := by
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hl
      intro a ha b hb
      rw [hw, Set.mem_singleton_iff] at ha hb
      exact ha.trans hb.symm
    exact hp.isTrail.notMem_support_of_subsingleton_neighborSet (fun h => x.property (by simpa using h.symm)) (fun h => y.property (by simpa using h.symm)) hsub hz
  have hwalk : ∀ {a b : V} (q : H.Walk a b) (hq : ∀ z ∈ q.support, z ≠ l),
      (H.induce ({l}ᶜ : Set V)).Reachable ⟨a, hq a q.start_mem_support⟩ ⟨b, hq b q.end_mem_support⟩ := by
    intro a b q
    induction q with
    | nil => intro _; exact Reachable.refl _
    | @cons a₁ b₁ c₁ h1 q ih =>
      intro hq
      have hq' : ∀ z ∈ q.support, z ≠ l := fun z hz => hq z (List.mem_cons_of_mem _ hz)
      have hstep : (H.induce ({l}ᶜ : Set V)).Adj
          ⟨a₁, hq a₁ (List.mem_cons_self ..)⟩ ⟨b₁, hq' b₁ q.start_mem_support⟩ := h1
      exact hstep.reachable.trans (ih hq')
  exact hwalk p hmem

end Helpers

section Pillar2

private lemma isBipartite_image_val {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {S : Finset α} (U : Finset (S : Set α))
    (hU : ((G.induce (S : Set α)).induce (U : Set (S : Set α))).IsBipartite) :
    (G.induce ((U.image Subtype.val : Finset α) : Set α)).IsBipartite := by
  obtain ⟨cU⟩ := hU
  let lift : ((U.image Subtype.val : Finset α) : Set α) → (U : Set (S : Set α)) := fun x =>
    have hx := Finset.mem_image.mp x.property
    ⟨hx.choose, hx.choose_spec.1⟩
  have hval : ∀ x, (lift x).val.val = x.val := fun x => (Finset.mem_image.mp x.property).choose_spec.2
  refine ⟨Coloring.mk (fun x => cU (lift x)) ?_⟩
  intro a b hab
  refine cU.valid ?_
  change G.Adj (lift a).val.val (lift b).val.val
  rw [hval a, hval b]
  exact hab

/-- Lemma 2.1 (Rooted DeLaViña–Waller Lemma):
For every finite connected graph `G` with `n ≥ 2` and every vertex `w`,
there exists a connected dominating set `D` with `w ∈ D` and `|D| + 1 ≤ b(G)`. -/
theorem rooted_lemma : ∀ (n : ℕ) {α : Type*} [Fintype α] [DecidableEq α],
    Fintype.card α = n → 2 ≤ n →
    ∀ (G : SimpleGraph α), G.Connected → ∀ (w : α),
      ∃ D : Finset α, IsConnDomSet G D ∧ w ∈ D ∧ D.card + 1 ≤ largestInducedBipartiteSubgraphSize G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α _ _ hcard hn2 G hG w
    classical
    haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    -- Base case `n = 2`
    by_cases hbase : n = 2
    · obtain ⟨w', hw'⟩ := exists_ne w
      have hall : ∀ x : α, x = w ∨ x = w' := by
        intro x; by_contra hnot; push Not at hnot
        have h3 : ({w, w', x} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hw'.symm, Ne.symm hnot.1]),
              Finset.card_insert_of_notMem (by simp [Ne.symm hnot.2]), Finset.card_singleton]
        have := Finset.card_le_univ ({w, w', x} : Finset α); omega
      have h_adj : G.Adj w w' := by
        obtain ⟨p⟩ := hG w w'
        cases p with
        | nil => exact (hw' rfl).elim
        | @cons _ z _ hwz _ =>
          rcases hall z with rfl | rfl
          · exact (hwz.ne rfl).elim
          · exact hwz
      have hD_conn : (G.induce (({w} : Finset α) : Set α)).Connected := by
        have : Nonempty (({w} : Finset α) : Set α) := ⟨⟨w, by simp⟩⟩
        refine ⟨fun x y => ?_⟩
        have hx : x.val = w := by simpa using x.property
        have hy : y.val = w := by simpa using y.property
        have : x = y := Subtype.ext (hx.trans hy.symm)
        rw [this]
      have hD_dom : ∀ x : α, x ∈ ({w} : Finset α) ∨ ∃ u ∈ ({w} : Finset α), G.Adj u x := by
        intro x; rcases hall x with rfl | rfl
        · left; simp
        · right; exact ⟨w, by simp, h_adj⟩
      have hbip : (G.induce ((Finset.univ : Finset α) : Set α)).IsBipartite :=
        ⟨Coloring.mk (fun x => if x.val = w then (0 : Fin 2) else 1) (by
          intro x y hxy
          rcases hall x.val with hx | hx <;> rcases hall y.val with hy | hy
          · exact (hxy.ne (Subtype.ext (hx.trans hy.symm))).elim
          · simp [hx, hy, hw']
          · simp [hx, hy, hw']
          · exact (hxy.ne (Subtype.ext (hx.trans hy.symm))).elim)⟩
      have hb_ge : 2 ≤ largestInducedBipartiteSubgraphSize G := by
        have := card_le_largestBip G Finset.univ hbip
        rwa [Finset.card_univ, hcard, hbase] at this
      exact ⟨{w}, ⟨hD_conn, hD_dom⟩, by simp, by simp; omega⟩
    -- Inductive step `n ≥ 3`: pick maximal connected induced bipartite set `B ∋ w`.
    let good : Finset (Finset α) := Finset.univ.filter fun s =>
      w ∈ s ∧ (G.induce (s : Set α)).Connected ∧ (G.induce (s : Set α)).IsBipartite
    have hgood_ne : good.Nonempty := by
      obtain ⟨w', hw'⟩ := exists_ne w
      obtain ⟨p⟩ := hG w w'
      have hex_adj : ∃ z : α, G.Adj w z := by
        cases p with
        | nil => exact (hw' rfl).elim
        | @cons _ z _ hwz _ => exact ⟨z, hwz⟩
      obtain ⟨z, hwz⟩ := hex_adj
      refine ⟨{w, z}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_, ?_⟩⟩
      · haveI : Nonempty (({w, z} : Finset α) : Set α) := ⟨⟨w, by simp⟩⟩
        refine ⟨fun x y => ?_⟩
        have hx : x.val = w ∨ x.val = z := by simpa using x.property
        have hy : y.val = w ∨ y.val = z := by simpa using y.property
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · rw [show x = y from Subtype.ext (hx.trans hy.symm)]
        · exact (show (G.induce (({w, z} : Finset α) : Set α)).Adj x y from by
            change G.Adj x.val y.val; rw [hx, hy]; exact hwz).reachable
        · exact (show (G.induce (({w, z} : Finset α) : Set α)).Adj x y from by
            change G.Adj x.val y.val; rw [hx, hy]; exact hwz.symm).reachable
        · rw [show x = y from Subtype.ext (hx.trans hy.symm)]
      · refine ⟨Coloring.mk (fun x => if x.val = w then (0 : Fin 2) else 1) ?_⟩
        intro x y hxy
        have hx : x.val = w ∨ x.val = z := by simpa using x.property
        have hy : y.val = w ∨ y.val = z := by simpa using y.property
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact (hxy.ne (Subtype.ext (hx.trans hy.symm))).elim
        · simp [hx, hy, hwz.ne.symm]
        · simp [hx, hy, hwz.ne.symm]
        · exact (hxy.ne (Subtype.ext (hx.trans hy.symm))).elim
    obtain ⟨B, hB_mem, hB_max⟩ := good.exists_max_image Finset.card hgood_ne
    have hB_props := (Finset.mem_filter.mp hB_mem).2
    have hwB : w ∈ B := hB_props.1
    have hB_conn : (G.induce (B : Set α)).Connected := hB_props.2.1
    have hB_bip : (G.induce (B : Set α)).IsBipartite := hB_props.2.2
    obtain ⟨cB⟩ := hB_bip
    have hB_ge2 : 2 ≤ B.card := by
      obtain ⟨w', hw'⟩ := exists_ne w
      obtain ⟨p⟩ := hG w w'
      have hex_adj : ∃ z : α, G.Adj w z := by
        cases p with
        | nil => exact (hw' rfl).elim
        | @cons _ z _ hwz _ => exact ⟨z, hwz⟩
      obtain ⟨z, hwz⟩ := hex_adj
      have hs_mem : ({w, z} : Finset α) ∈ good := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, ?_, ?_⟩
        · haveI : Nonempty (({w, z} : Finset α) : Set α) := ⟨⟨w, by simp⟩⟩
          refine ⟨fun x y => ?_⟩
          have hx : x.val = w ∨ x.val = z := by simpa using x.property
          have hy : y.val = w ∨ y.val = z := by simpa using y.property
          rcases hx with hx | hx <;> rcases hy with hy | hy
          · rw [show x = y from Subtype.ext (hx.trans hy.symm)]
          · exact (show (G.induce (({w, z} : Finset α) : Set α)).Adj x y from by
              change G.Adj x.val y.val; rw [hx, hy]; exact hwz).reachable
          · exact (show (G.induce (({w, z} : Finset α) : Set α)).Adj x y from by
              change G.Adj x.val y.val; rw [hx, hy]; exact hwz.symm).reachable
          · rw [show x = y from Subtype.ext (hx.trans hy.symm)]
        · refine ⟨Coloring.mk (fun x => if x.val = w then (0 : Fin 2) else 1) ?_⟩
          intro x y hxy
          have hx : x.val = w ∨ x.val = z := by simpa using x.property
          have hy : y.val = w ∨ y.val = z := by simpa using y.property
          rcases hx with hx | hx <;> rcases hy with hy | hy
          · exact (hxy.ne (Subtype.ext (hx.trans hy.symm))).elim
          · simp [hx, hy, hwz.ne.symm]
          · simp [hx, hy, hwz.ne.symm]
          · exact (hxy.ne (Subtype.ext (hx.trans hy.symm))).elim
      have := hB_max {w, z} hs_mem
      rw [Finset.card_pair hwz.ne] at this
      exact this
    -- Define `N_B` and `R`.
    let NB : Finset α := Finset.univ.filter fun y => y ∉ B ∧ ∃ u ∈ B, G.Adj u y
    let R : Finset α := Finset.univ \ (B ∪ NB)
    -- Step (i): every `y ∈ NB` sees BOTH colors of `cB` in `B`.
    have hNB_both : ∀ y ∈ NB, ∀ col : Fin 2, ∃ u : B, cB u = col ∧ G.Adj u.val y := by
      intro y hy col
      by_contra hnone; push Not at hnone
      have hy_notB : y ∉ B := (Finset.mem_filter.mp hy).2.1
      obtain ⟨u0, hu0B, hu0y⟩ := (Finset.mem_filter.mp hy).2.2
      have hconn' : (G.induce ((insert y B : Finset α) : Set α)).Connected := by
        have : Nonempty ((insert y B : Finset α) : Set α) := ⟨⟨w, by simp [hwB]⟩⟩
        have hlift : ∀ (a b : B),
            (G.induce ((insert y B : Finset α) : Set α)).Reachable
              ⟨a.val, by simp⟩ ⟨b.val, by simp⟩ := by
          intro a b
          obtain ⟨p⟩ := hB_conn a b
          induction p with
          | nil => exact Reachable.refl _
          | @cons a₁ b₁ c₁ h1 _ ih =>
            exact (show (G.induce ((insert y B : Finset α) : Set α)).Adj
              ⟨a₁.val, by simp⟩ ⟨b₁.val, by simp⟩ from h1).reachable.trans ih
        have htoB : ∀ x : ((insert y B : Finset α) : Set α),
            ∃ b : B, (G.induce ((insert y B : Finset α) : Set α)).Reachable x
              ⟨b.val, by simp⟩ := by
          intro x
          have hx : x.val = y ∨ x.val ∈ B := by simpa using x.property
          rcases hx with hx | hx
          · refine ⟨⟨u0, hu0B⟩, ?_⟩
            exact (show (G.induce ((insert y B : Finset α) : Set α)).Adj x ⟨u0, by simp [hu0B]⟩ from by
              change G.Adj x.val u0; rw [hx]; exact hu0y.symm).reachable
          · exact ⟨⟨x.val, hx⟩, Reachable.refl _⟩
        refine ⟨fun x z => ?_⟩
        obtain ⟨bx, hbx⟩ := htoB x
        obtain ⟨bz, hbz⟩ := htoB z
        exact hbx.trans ((hlift bx bz).trans hbz.symm)
      have hbip' : (G.induce ((insert y B : Finset α) : Set α)).IsBipartite := by
        refine ⟨Coloring.mk (fun x =>
          if hx : x.val ∈ B then cB ⟨x.val, hx⟩ else col) ?_⟩
        intro a b hab
        by_cases ha : a.val ∈ B
        · by_cases hb : b.val ∈ B
          · simp only [ha, hb, ↓reduceDIte]
            exact cB.valid (show (G.induce (B : Set α)).Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ from hab)
          · have hby : b.val = y := (by simpa [hb] using b.property)
            simp only [ha, hb, ↓reduceDIte]
            intro heq
            have hadj : G.Adj a.val y := by change G.Adj a.val b.val at hab; rwa [hby] at hab
            exact hnone ⟨a.val, ha⟩ heq hadj
        · by_cases hb : b.val ∈ B
          · have hay : a.val = y := (by simpa [ha] using a.property)
            simp only [ha, hb, ↓reduceDIte]
            intro heq
            have hadj : G.Adj b.val y := by change G.Adj a.val b.val at hab; rw [hay] at hab; exact hab.symm
            exact hnone ⟨b.val, hb⟩ heq.symm hadj
          · have hay : a.val = y := (by simpa [ha] using a.property)
            have hby : b.val = y := (by simpa [hb] using b.property)
            exact (hab.ne (Subtype.ext (hay.trans hby.symm))).elim
      have hins_mem : insert y B ∈ good :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hwB], hconn', hbip'⟩
      have hle := hB_max (insert y B) hins_mem
      rw [Finset.card_insert_of_notMem hy_notB] at hle
      omega
    -- Step (ii): spanning tree `T` of `G[B]`, pick a leaf `l ≠ w`.
    obtain ⟨TB, hTB_le, hTB_tree⟩ := hB_conn.exists_isTree_le
    have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
    obtain ⟨l₁, l₂, hlne, hl₁, hl₂⟩ := tree_exists_two_leaves TB hTB_tree
    let l : B := if l₁.val = w then l₂ else l₁
    have hl_ne_w : l.val ≠ w := by
      dsimp [l]; split_ifs with h
      · intro h2; exact hlne (Subtype.ext (h.trans h2.symm))
      · exact h
    have hl_deg : (TB.neighborSet l).ncard = 1 := by
      dsimp [l]; split_ifs <;> assumption
    let B' : Finset α := B.erase l.val
    have hwB' : w ∈ B' := Finset.mem_erase.mpr ⟨hl_ne_w.symm, hwB⟩
    have hB'_card : B'.card + 1 = B.card := Finset.card_erase_add_one l.property
    have hB'_conn : (G.induce (B' : Set α)).Connected := by
      have hTB_conn' := connected_erase_leaf TB hTB_tree.connected l hl_deg
      have : Nonempty (B' : Set α) := ⟨⟨w, hwB'⟩⟩
      refine ⟨fun x y => ?_⟩
      have hxB : x.val ∈ B := Finset.mem_of_mem_erase x.property
      have hyB : y.val ∈ B := Finset.mem_of_mem_erase y.property
      have hxne : (⟨x.val, hxB⟩ : B) ≠ l := fun h => (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val h)
      have hyne : (⟨y.val, hyB⟩ : B) ≠ l := fun h => (Finset.mem_erase.mp y.property).1 (congrArg Subtype.val h)
      obtain ⟨p⟩ := hTB_conn' ⟨⟨x.val, hxB⟩, by simpa using hxne⟩ ⟨⟨y.val, hyB⟩, by simpa using hyne⟩
      have hmap : ∀ {a b : ({l}ᶜ : Set B)} (q : (TB.induce ({l}ᶜ : Set B)).Walk a b),
          (G.induce (B' : Set α)).Reachable
            ⟨a.val.val, Finset.mem_erase.mpr ⟨fun h => a.property (by simpa using Subtype.ext h), a.val.property⟩⟩
            ⟨b.val.val, Finset.mem_erase.mpr ⟨fun h => b.property (by simpa using Subtype.ext h), b.val.property⟩⟩ := by
        intro a b q
        induction q with
        | nil => exact Reachable.refl _
        | @cons a₁ b₁ c₁ h1 _ ih =>
          have hstep : (G.induce (B' : Set α)).Adj
              ⟨a₁.val.val, Finset.mem_erase.mpr ⟨fun h => a₁.property (by simpa using Subtype.ext h), a₁.val.property⟩⟩
              ⟨b₁.val.val, Finset.mem_erase.mpr ⟨fun h => b₁.property (by simpa using Subtype.ext h), b₁.val.property⟩⟩ :=
            hTB_le h1
          exact hstep.reachable.trans ih
      exact hmap p
    have hl_nb_B' : ∃ u ∈ B', G.Adj u l.val := by
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hl_deg
      have hadj : TB.Adj l z := by
        have hmem : z ∈ TB.neighborSet l := by rw [hz]; simp
        exact hmem
      exact ⟨z.val, Finset.mem_erase.mpr ⟨fun h => hadj.ne (Subtype.ext h.symm), z.property⟩, (hTB_le hadj).symm⟩
    have hNB_nb_B' : ∀ y ∈ NB, ∃ u ∈ B', G.Adj u y := by
      intro y hy
      obtain ⟨u0, hu0c, hu0y⟩ := hNB_both y hy 0
      obtain ⟨u1, hu1c, hu1y⟩ := hNB_both y hy 1
      have hne : u0 ≠ u1 := fun h => by rw [h, hu1c] at hu0c; exact (by decide : (1 : Fin 2) ≠ 0) hu0c
      by_cases h0 : u0 = l
      · have h1 : u1 ≠ l := fun h => hne (h0.trans h.symm)
        exact ⟨u1.val, Finset.mem_erase.mpr ⟨fun h => h1 (Subtype.ext h), u1.property⟩, hu1y⟩
      · exact ⟨u0.val, Finset.mem_erase.mpr ⟨fun h => h0 (Subtype.ext h), u0.property⟩, hu0y⟩
    -- Step (iii): apply induction hypothesis to every connected component of `G[R]`.
    let GR : SimpleGraph R := G.induce (R : Set α)
    let comps : Finset GR.ConnectedComponent := Finset.univ
    have hR_no_B : ∀ (r : α), r ∈ R → ∀ u ∈ B, ¬ G.Adj u r := by
      intro r hr u hu hadj
      have hnot : r ∉ B ∪ NB := (Finset.mem_sdiff.mp hr).2
      apply hnot
      refine Finset.mem_union_right B ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun hrB => hnot (Finset.mem_union_left NB hrB), ⟨u, hu, hadj⟩⟩
    have hcomp_data : ∀ C : GR.ConnectedComponent,
        ∃ (D_C : Finset α) (y_C : α) (U_C : Finset α),
          y_C ∈ NB ∧
          (∀ x ∈ D_C, ∃ r : R, r ∈ C.supp ∧ r.val = x) ∧
          (∀ x ∈ U_C, ∃ r : R, r ∈ C.supp ∧ r.val = x) ∧
          (G.induce (U_C : Set α)).IsBipartite ∧
          D_C.card + 1 ≤ U_C.card ∧
          (∀ (z : α) (hzR : z ∈ R), (⟨z, hzR⟩ : R) ∈ C.supp → z ∈ D_C ∨ z = y_C ∨ ∃ u ∈ insert y_C D_C, G.Adj u z) ∧
          (D_C = ∅ ∨ ∃ r ∈ D_C, G.Adj y_C r ∧ (G.induce (D_C : Set α)).Connected) := by
      intro C
      -- Find an edge between `C` and `NB` by walking from `C` to `w ∈ B`.
      let Cset : Finset α := C.supp.toFinset.image Subtype.val
      have hC_ne : C.supp.Nonempty := C.nonempty_supp
      obtain ⟨r0, hr0⟩ := hC_ne
      obtain ⟨p⟩ := hG r0.val w
      have hex_exit : ∀ {a b : α} (q : G.Walk a b), a ∈ Cset → b ∉ Cset →
          ∃ r ∈ Cset, ∃ y ∉ Cset, G.Adj r y := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact (hb ha).elim
        | @cons a₁ b₁ c₁ h1 q ih =>
          intro ha hc
          by_cases hb : b₁ ∈ Cset
          · exact ih hb hc
          · exact ⟨a₁, ha, b₁, hb, h1⟩
      have hr0_mem : r0.val ∈ Cset := Finset.mem_image.mpr ⟨r0, Set.mem_toFinset.mpr hr0, rfl⟩
      have hw_not_C : w ∉ Cset := by
        intro hwC
        obtain ⟨x, _, hxw⟩ := Finset.mem_image.mp hwC
        have hxR : w ∈ R := hxw ▸ x.property
        exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_left NB hwB)
      obtain ⟨rC, hrC_mem, yC, hyC_notC, hrc_yc⟩ := hex_exit p hr0_mem hw_not_C
      obtain ⟨rC_sub, hrC_supp, hrC_eq⟩ := Finset.mem_image.mp hrC_mem
      have hyC_NB : yC ∈ NB := by
        by_contra hnotNB
        by_cases hyB : yC ∈ B
        · exact hR_no_B rC (hrC_eq ▸ rC_sub.property) yC hyB hrc_yc.symm
        · have hyR : yC ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ yC, by simp [hyB, hnotNB]⟩
          have hreach : GR.Reachable rC_sub ⟨yC, hyR⟩ :=
            (show GR.Adj rC_sub ⟨yC, hyR⟩ from by change G.Adj rC_sub.val yC; rwa [hrC_eq]).reachable
          have hy_supp : (⟨yC, hyR⟩ : R) ∈ C.supp := by
            have := ConnectedComponent.sound hreach
            change GR.connectedComponentMk ⟨yC, hyR⟩ = C
            rw [← this]; exact Set.mem_toFinset.mp hrC_supp
          exact hyC_notC (Finset.mem_image.mpr ⟨⟨yC, hyR⟩, Set.mem_toFinset.mpr hy_supp, rfl⟩)
      -- Let `GC` be the induced subgraph on `Cset`.
      let GC := G.induce (Cset : Set α)
      have hCset_card_lt : Cset.card < n := by
        have hsub : Cset ⊆ R := by
          intro x hx; obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx; exact z.property
        have hw_not_R : w ∉ R := fun hwR => (Finset.mem_sdiff.mp hwR).2 (Finset.mem_union_left NB hwB)
        have hlt : R.card < Fintype.card α := by
          rw [← Finset.card_univ]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ R, fun h => hw_not_R (h ▸ Finset.mem_univ w)⟩)
        have := Finset.card_le_card hsub; omega
      have hCset_pos : 1 ≤ Cset.card := Finset.card_pos.mpr ⟨rC, hrC_mem⟩
      -- Case split on `|Cset| = 1` vs `|Cset| ≥ 2`.
      by_cases hc1 : Cset.card = 1
      · refine ⟨∅, yC, {rC}, hyC_NB, fun _ hx => (Finset.notMem_empty _ hx).elim, ?_, ?_, by simp, ?_, Or.inl rfl⟩
        · intro x hx; simp only [Finset.mem_singleton] at hx; rw [hx]
          exact ⟨rC_sub, Set.mem_toFinset.mp hrC_supp, hrC_eq⟩
        · refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
          intro a b hab
          have ha : a.val = rC := by simpa using a.property
          have hb : b.val = rC := by simpa using b.property
          exact (hab.ne (Subtype.ext (ha.trans hb.symm))).elim
        · intro z hzR hz_supp
          have hz_C : z ∈ Cset := Finset.mem_image.mpr ⟨⟨z, hzR⟩, Set.mem_toFinset.mpr hz_supp, rfl⟩
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
          have hz_eq : z = rC := by rw [ha] at hz_C hrC_mem; simp at hz_C hrC_mem; exact hz_C.trans hrC_mem.symm
          exact Or.inr (Or.inr ⟨yC, by simp, hz_eq ▸ hrc_yc.symm⟩)
      · have hCset_ge2 : 2 ≤ Cset.card := by omega
        have hGC_conn : GC.Connected := by
          have : Nonempty (Cset : Set α) := ⟨⟨rC, hrC_mem⟩⟩
          refine ⟨fun x y => ?_⟩
          obtain ⟨a, ha_supp, ha_eq⟩ := Finset.mem_image.mp x.property
          obtain ⟨b, hb_supp, hb_eq⟩ := Finset.mem_image.mp y.property
          have hreach : GR.Reachable a b := ConnectedComponent.exact ((Set.mem_toFinset.mp ha_supp).trans (Set.mem_toFinset.mp hb_supp).symm)
          obtain ⟨q⟩ := hreach
          have hmap : ∀ {u v : R} (q' : GR.Walk u v) (hu : u ∈ C.supp) (hv : v ∈ C.supp),
              GC.Reachable
                ⟨u.val, Finset.mem_image.mpr ⟨u, Set.mem_toFinset.mpr hu, rfl⟩⟩
                ⟨v.val, Finset.mem_image.mpr ⟨v, Set.mem_toFinset.mpr hv, rfl⟩⟩ := by
            intro u v q'
            induction q' with
            | nil => intro _ _; exact Reachable.refl _
            | @cons u₁ v₁ w₁ h1 q'' ih' =>
              intro hu hw
              have hv : v₁ ∈ C.supp := by
                change GR.connectedComponentMk v₁ = C
                rw [← ConnectedComponent.sound h1.reachable]; exact hu
              have hstep : GC.Adj
                  ⟨u₁.val, Finset.mem_image.mpr ⟨u₁, Set.mem_toFinset.mpr hu, rfl⟩⟩
                  ⟨v₁.val, Finset.mem_image.mpr ⟨v₁, Set.mem_toFinset.mpr hv, rfl⟩⟩ := h1
              exact hstep.reachable.trans (ih' hv hw)
          have hr := hmap q (by simpa using ha_supp) (by simpa using hb_supp)
          convert hr using 1 <;> apply Subtype.ext <;> simp [ha_eq, hb_eq]
        have hcard_GC : Fintype.card (Cset : Set α) = Cset.card := Fintype.card_coe Cset
        obtain ⟨Dsub, hDsub, hrC_in, hDsub_bip⟩ :=
          ih Cset.card hCset_card_lt hcard_GC hCset_ge2 GC hGC_conn ⟨rC, hrC_mem⟩
        obtain ⟨Usub, hUsub_bip, hUsub_card⟩ := exists_largestBip GC
        let D_C : Finset α := Dsub.image Subtype.val
        let U_C : Finset α := Usub.image Subtype.val
        refine ⟨D_C, yC, U_C, hyC_NB, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨a, ha_supp, ha_eq⟩ := Finset.mem_image.mp z.property
          exact ⟨a, Set.mem_toFinset.mp ha_supp, ha_eq⟩
        · intro x hx
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨a, ha_supp, ha_eq⟩ := Finset.mem_image.mp z.property
          exact ⟨a, Set.mem_toFinset.mp ha_supp, ha_eq⟩
        · exact isBipartite_image_val Usub hUsub_bip
        · have h1 : D_C.card = Dsub.card := Finset.card_image_of_injective _ Subtype.val_injective
          have h2 : U_C.card = Usub.card := Finset.card_image_of_injective _ Subtype.val_injective
          rw [h1, h2, hUsub_card]
          exact hDsub_bip
        · intro z hzR hz_supp
          have hz_C : z ∈ Cset := Finset.mem_image.mpr ⟨⟨z, hzR⟩, Set.mem_toFinset.mpr hz_supp, rfl⟩
          rcases hDsub.2 ⟨z, hz_C⟩ with hmem | ⟨u, hu, hadj⟩
          · left; exact Finset.mem_image.mpr ⟨⟨z, hz_C⟩, hmem, rfl⟩
          · right; right
            exact ⟨u.val, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, rfl⟩), hadj⟩
        · right
          refine ⟨rC, Finset.mem_image.mpr ⟨⟨rC, hrC_mem⟩, hrC_in, rfl⟩, hrc_yc.symm, ?_⟩
          have : Nonempty (D_C : Set α) := ⟨⟨rC, Finset.mem_image.mpr ⟨⟨rC, hrC_mem⟩, hrC_in, rfl⟩⟩⟩
          refine ⟨fun x y => ?_⟩
          obtain ⟨a, haD, ha_eq⟩ := Finset.mem_image.mp x.property
          obtain ⟨b, hbD, hb_eq⟩ := Finset.mem_image.mp y.property
          obtain ⟨q⟩ := hDsub.1 ⟨a, haD⟩ ⟨b, hbD⟩
          have hmap : ∀ {u v : (Dsub : Set (Cset : Set α))} (q' : (GC.induce (Dsub : Set (Cset : Set α))).Walk u v),
              (G.induce (D_C : Set α)).Reachable
                ⟨u.val.val, Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩⟩
                ⟨v.val.val, Finset.mem_image.mpr ⟨v.val, v.property, rfl⟩⟩ := by
            intro u v q'
            induction q' with
            | nil => exact Reachable.refl _
            | @cons u₁ v₁ w₁ h1 _ ih' =>
              exact (show (G.induce (D_C : Set α)).Adj
                ⟨u₁.val.val, Finset.mem_image.mpr ⟨u₁.val, u₁.property, rfl⟩⟩
                ⟨v₁.val.val, Finset.mem_image.mpr ⟨v₁.val, v₁.property, rfl⟩⟩ from h1).reachable.trans ih'
          have hr := hmap q
          convert hr using 1 <;> apply Subtype.ext <;> simp [ha_eq, hb_eq]
    -- Choose `(D_C, y_C, U_C)` for each component `C`.
    choose DC yC UC hyC_NB hDC_sub hUC_sub hUC_bip hDC_le_UC hDC_dom hDC_conn using hcomp_data
    let D : Finset α := B' ∪ comps.biUnion (fun C => insert (yC C) (DC C))
    let U : Finset α := B ∪ comps.biUnion UC
    have hwD : w ∈ D := Finset.mem_union_left _ hwB'
    -- `D` is connected.
    have hD_conn : (G.induce (D : Set α)).Connected := by
      have : Nonempty (D : Set α) := ⟨⟨w, hwD⟩⟩
      have hB'_reach : ∀ (x : α) (hx : x ∈ B'),
          (G.induce (D : Set α)).Reachable ⟨x, Finset.mem_union_left _ hx⟩ ⟨w, hwD⟩ := by
        intro x hx
        obtain ⟨q⟩ := hB'_conn ⟨x, hx⟩ ⟨w, hwB'⟩
        have hmap : ∀ {a b : (B' : Set α)} (q' : (G.induce (B' : Set α)).Walk a b),
            (G.induce (D : Set α)).Reachable
              ⟨a.val, Finset.mem_union_left _ a.property⟩ ⟨b.val, Finset.mem_union_left _ b.property⟩ := by
          intro a b q'
          induction q' with
          | nil => exact Reachable.refl _
          | @cons a₁ b₁ c₁ h1 _ ih' =>
            exact (show (G.induce (D : Set α)).Adj
              ⟨a₁.val, Finset.mem_union_left _ a₁.property⟩
              ⟨b₁.val, Finset.mem_union_left _ b₁.property⟩ from h1).reachable.trans ih'
        exact hmap q
      have hto_w : ∀ x : (D : Set α), (G.induce (D : Set α)).Reachable x ⟨w, hwD⟩ := by
        intro x
        rcases Finset.mem_union.mp x.property with hxB' | hxC
        · exact hB'_reach x.val hxB'
        · obtain ⟨C, _, hx_in⟩ := Finset.mem_biUnion.mp hxC
          obtain ⟨u, huB', hu_y⟩ := hNB_nb_B' (yC C) (hyC_NB C)
          have hy_mem : yC C ∈ D := Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_insert_self _ _⟩)
          have hy_to_w : (G.induce (D : Set α)).Reachable ⟨yC C, hy_mem⟩ ⟨w, hwD⟩ :=
            (show (G.induce (D : Set α)).Adj ⟨yC C, hy_mem⟩ ⟨u, Finset.mem_union_left _ huB'⟩ from
              hu_y.symm).reachable.trans (hB'_reach u huB')
          rcases Finset.mem_insert.mp hx_in with hxy | hxDC
          · exact (show x = ⟨yC C, hy_mem⟩ from Subtype.ext hxy) ▸ hy_to_w
          · rcases hDC_conn C with hempty | ⟨r, hrDC, hyr, hconnC⟩
            · rw [hempty] at hxDC; exact (Finset.notMem_empty _ hxDC).elim
            · obtain ⟨q⟩ := hconnC ⟨x.val, hxDC⟩ ⟨r, hrDC⟩
              have hmap : ∀ {a b : (DC C : Set α)} (q' : (G.induce (DC C : Set α)).Walk a b),
                  (G.induce (D : Set α)).Reachable
                    ⟨a.val, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_insert_of_mem a.property⟩)⟩
                    ⟨b.val, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_insert_of_mem b.property⟩)⟩ := by
                intro a b q'
                induction q' with
                | nil => exact Reachable.refl _
                | @cons a₁ b₁ c₁ h1 _ ih' =>
                  exact (show (G.induce (D : Set α)).Adj
                    ⟨a₁.val, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_insert_of_mem a₁.property⟩)⟩
                    ⟨b₁.val, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_insert_of_mem b₁.property⟩)⟩
                    from h1).reachable.trans ih'
              have hr_to_y : (G.induce (D : Set α)).Reachable
                  ⟨r, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_insert_of_mem hrDC⟩)⟩
                  ⟨yC C, hy_mem⟩ :=
                (show (G.induce (D : Set α)).Adj
                  ⟨r, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_insert_of_mem hrDC⟩)⟩
                  ⟨yC C, hy_mem⟩ from hyr.symm).reachable
              exact (hmap q).trans (hr_to_y.trans hy_to_w)
      exact ⟨fun x y => (hto_w x).trans (hto_w y).symm⟩
    -- `D` dominates `G`.
    have hD_dom : ∀ z : α, z ∈ D ∨ ∃ u ∈ D, G.Adj u z := by
      intro z
      by_cases hzB : z ∈ B
      · by_cases hzl : z = l.val
        · subst hzl
          obtain ⟨u, huB', hul⟩ := hl_nb_B'
          exact Or.inr ⟨u, Finset.mem_union_left _ huB', hul⟩
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzl, hzB⟩))
      · by_cases hzNB : z ∈ NB
        · obtain ⟨u, huB', huz⟩ := hNB_nb_B' z hzNB
          exact Or.inr ⟨u, Finset.mem_union_left _ huB', huz⟩
        · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzB, hzNB]⟩
          let C := GR.connectedComponentMk ⟨z, hzR⟩
          have hz_supp : (⟨z, hzR⟩ : R) ∈ C.supp := rfl
          rcases hDC_dom C z hzR hz_supp with hmem | hy | ⟨u, hu, huz⟩
          · exact Or.inl (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_insert_of_mem hmem⟩))
          · exact Or.inl (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, hy ▸ Finset.mem_insert_self _ _⟩))
          · exact Or.inr ⟨u, Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, hu⟩), huz⟩
    -- `U = B ∪ ⋃_C U_C` is induced bipartite (no edges between `B` and `R`, or between distinct components).
    have hU_bip : (G.induce (U : Set α)).IsBipartite := by
      have hcol : ∀ C : GR.ConnectedComponent, (G.induce (UC C : Set α)).Coloring (Fin 2) :=
        fun C => (hUC_bip C).some
      have hmem_comp : ∀ (x : α) (hx : x ∈ comps.biUnion UC),
          ∃ C : GR.ConnectedComponent, x ∈ UC C := by
        intro x hx
        obtain ⟨C, _, h⟩ := Finset.mem_biUnion.mp hx
        exact ⟨C, h⟩
      refine ⟨Coloring.mk (fun x =>
        if hxB : x.val ∈ B then cB ⟨x.val, hxB⟩
        else
          let hxC : x.val ∈ comps.biUnion UC := (Finset.mem_union.mp x.property).resolve_left hxB
          let C := (hmem_comp x.val hxC).choose
          hcol C ⟨x.val, (hmem_comp x.val hxC).choose_spec⟩) ?_⟩
      intro a b hab
      by_cases haB : a.val ∈ B
      · by_cases hbB : b.val ∈ B
        · simp only [haB, hbB, ↓reduceDIte]
          exact cB.valid (show (G.induce (B : Set α)).Adj ⟨a.val, haB⟩ ⟨b.val, hbB⟩ from hab)
        · have hbC := (Finset.mem_union.mp b.property).resolve_left hbB
          obtain ⟨C, hC⟩ := hmem_comp b.val hbC
          obtain ⟨r, _, hr_eq⟩ := hUC_sub C b.val hC
          exact (hR_no_B b.val (hr_eq ▸ r.property) a.val haB hab).elim
      · by_cases hbB : b.val ∈ B
        · have haC := (Finset.mem_union.mp a.property).resolve_left haB
          obtain ⟨C, hC⟩ := hmem_comp a.val haC
          obtain ⟨r, _, hr_eq⟩ := hUC_sub C a.val hC
          exact (hR_no_B a.val (hr_eq ▸ r.property) b.val hbB hab.symm).elim
        · have haC := (Finset.mem_union.mp a.property).resolve_left haB
          have hbC := (Finset.mem_union.mp b.property).resolve_left hbB
          let Ca := (hmem_comp a.val haC).choose
          let Cb := (hmem_comp b.val hbC).choose
          have ha_in : a.val ∈ UC Ca := (hmem_comp a.val haC).choose_spec
          have hb_in : b.val ∈ UC Cb := (hmem_comp b.val hbC).choose_spec
          obtain ⟨ra, hra_supp, hra_eq⟩ := hUC_sub Ca a.val ha_in
          obtain ⟨rb, hrb_supp, hrb_eq⟩ := hUC_sub Cb b.val hb_in
          have hCab : Ca = Cb := by
            have hreach : GR.Reachable ra rb :=
              (show GR.Adj ra rb from by change G.Adj ra.val rb.val; rwa [hra_eq, hrb_eq]).reachable
            exact hra_supp.symm.trans ((ConnectedComponent.sound hreach).trans hrb_supp)
          simp only [haB, hbB, ↓reduceDIte]
          have hceq : ∀ (C₁ C₂ : GR.ConnectedComponent) (h : C₁ = C₂)
              (h₁ : b.val ∈ UC C₁) (h₂ : b.val ∈ UC C₂),
              hcol C₂ ⟨b.val, h₂⟩ = hcol C₁ ⟨b.val, h₁⟩ := by
            intro C₁ C₂ h h₁ h₂; subst h; rfl
          have hceq := hceq Ca Cb hCab (hCab ▸ hb_in) hb_in
          rw [hceq]
          exact (hcol Ca).valid (show (G.induce (UC Ca : Set α)).Adj ⟨a.val, ha_in⟩ ⟨b.val, hCab ▸ hb_in⟩ from hab)
    -- Cardinality comparison: `|D| + 1 ≤ |U| ≤ b(G)`.
    have hdisj_BU : Disjoint B (comps.biUnion UC) := by
      rw [Finset.disjoint_left]
      intro x hxB hxC
      obtain ⟨C, _, h⟩ := Finset.mem_biUnion.mp hxC
      obtain ⟨r, _, hr_eq⟩ := hUC_sub C x h
      have hxR : x ∈ R := hr_eq ▸ r.property
      exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_left NB hxB)
    have hpair_disj : Set.PairwiseDisjoint (comps : Set GR.ConnectedComponent) UC := by
      intro C₁ _ C₂ _ hne
      change Disjoint (UC C₁) (UC C₂)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨r1, hr1, hr1_eq⟩ := hUC_sub C₁ x hx1
      obtain ⟨r2, hr2, hr2_eq⟩ := hUC_sub C₂ x hx2
      have hreq : r1 = r2 := Subtype.ext (hr1_eq.trans hr2_eq.symm)
      exact hne (hr1.symm.trans ((congrArg GR.connectedComponentMk hreq).trans hr2))
    have hD_le : D.card ≤ B'.card + ∑ C ∈ comps, ((DC C).card + 1) := by
      calc
        D.card ≤ B'.card + (comps.biUnion (fun C => insert (yC C) (DC C))).card :=
          Finset.card_union_le _ _
        _ ≤ B'.card + ∑ C ∈ comps, (insert (yC C) (DC C)).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ B'.card + ∑ C ∈ comps, ((DC C).card + 1) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun C _ => Finset.card_insert_le _ _) _
    have hsum_le : ∑ C ∈ comps, ((DC C).card + 1) ≤ ∑ C ∈ comps, (UC C).card :=
      Finset.sum_le_sum fun C _ => hDC_le_UC C
    have hU_card : U.card = B.card + ∑ C ∈ comps, (UC C).card := by
      rw [Finset.card_union_of_disjoint hdisj_BU, Finset.card_biUnion hpair_disj]
    have hU_le_b : U.card ≤ largestInducedBipartiteSubgraphSize G :=
      card_le_largestBip G U hU_bip
    exact ⟨D, ⟨hD_conn, hD_dom⟩, hwD, by omega⟩

/-- DW08 Theorem 4 (WOWII 173): `γ_c(G) + 1 ≤ b(G)` for every connected graph with `n ≥ 2`. -/
theorem connDomNumber_add_one_le {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hG : G.Connected) :
    connDomNumber G + 1 ≤ largestInducedBipartiteSubgraphSize G := by
  obtain ⟨w⟩ := hG.nonempty
  obtain ⟨D, hD, -, hDb⟩ := rooted_lemma (Fintype.card α) rfl Fintype.one_lt_card G hG w
  have hγ := connDomNumber_le_card G hD
  omega

/-- Full proof of WOWII Conjecture 183 for EVERY connected graph outside the residual case
`(r odd ∧ r ≥ 3 ∧ Δ(G²) + r = n + 1)`. -/
theorem conjecture183_nonresidual {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hnonres : ¬ (3 ≤ G.radius.toNat ∧ G.radius.toNat % 2 = 1 ∧
      (open scoped Classical in (graphSquare G).maxDegree + G.radius.toNat = Fintype.card α + 1))) :
    open scoped Classical in
    ((graphSquare G).maxDegree : ℝ) + 2 * (graphSquare G).radius.toNat ≤ Ls G + b G := by
  classical
  by_cases hc2 : Fintype.card α = 2
  · exact conjecture183_card_eq_two G hG hc2
  have h3 : 3 ≤ Fintype.card α := by
    have := Fintype.one_lt_card (α := α); omega
  have hF1 : Ls G + (connDomNumber G : ℝ) = (Fintype.card α : ℝ) :=
    Ls_add_connDomNumber_eq G hG h3
  have hR : (graphSquare G).radius.toNat = (G.radius.toNat + 1) / 2 :=
    radius_graphSquare hG
  have hD : (graphSquare G).maxDegree + G.radius.toNat ≤ Fintype.card α + 1 :=
    maxDegree_graphSquare_add_radius_le G hG
  have hD' : (graphSquare G).maxDegree + 1 ≤ Fintype.card α :=
    maxDegree_graphSquare_lt G
  have hA : connDomNumber G + 1 ≤ largestInducedBipartiteSubgraphSize G :=
    connDomNumber_add_one_le G hG
  have hnat : (graphSquare G).maxDegree + 2 * (graphSquare G).radius.toNat ≤
      Fintype.card α + 1 := by
    rw [hR]
    omega
  have hnat_r : ((graphSquare G).maxDegree : ℝ) + 2 * ((graphSquare G).radius.toNat : ℝ) ≤
      (Fintype.card α : ℝ) + 1 := by exact_mod_cast hnat
  have hA_r : (connDomNumber G : ℝ) + 1 ≤ b G := by
    unfold b; exact_mod_cast hA
  linarith

end Pillar2


section ResidualGeFour

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- Helper: in any connected graph, for a walk `p : x → y` of length `G.dist x y`,
`G.dist x (p.getVert i) = i` for all `i ≤ p.length`. -/
private lemma dist_getVert_eq {G : SimpleGraph α} (hG : G.Connected) {x y : α}
    (p : G.Walk x y) (hp : p.length = G.dist x y) {i : ℕ} (hi : i ≤ p.length) :
    G.dist x (p.getVert i) = i := by
  have h1 : ∀ {a b : α} (q : G.Walk a b) (k : ℕ), G.dist a (q.getVert k) ≤ k := by
    intro a b q
    induction q with
    | nil => intro k; simp
    | @cons a₁ b₁ c₁ h1 q ih =>
      intro k; cases k with
      | zero => simp
      | succ m =>
        simp only [Walk.getVert_cons_succ]
        have := SimpleGraph.dist_eq_one_iff_adj.mpr h1
        have := ih m
        have := SimpleGraph.Connected.dist_triangle hG (u := a₁) (v := b₁) (w := q.getVert m)
        omega
  have h2 : ∀ {a b : α} (q : G.Walk a b) (k : ℕ), k ≤ q.length →
      G.dist (q.getVert k) b ≤ q.length - k := by
    intro a b q
    induction q with
    | nil => intro k hk; simp at hk; subst hk; simp
    | @cons a₁ b₁ c₁ h1 q ih =>
      intro k hk; cases k with
      | zero => simpa using SimpleGraph.dist_le (Walk.cons h1 q)
      | succ m =>
        simp only [Walk.getVert_cons_succ, Walk.length_cons] at hk ⊢
        have := ih m (by omega); omega
  have hle1 := h1 p i
  have hle2 := h2 p i hi
  have htri := SimpleGraph.Connected.dist_triangle hG (u := x) (v := p.getVert i) (w := y)
  omega

omit [Fintype α] [DecidableEq α] in
/-- Triangle inequality for adjacent vertices: `|d(x, u) - d(x, v)| ≤ 1`. -/
private lemma dist_adj_le_succ {G : SimpleGraph α} (hG : G.Connected) {x u v : α}
    (huv : G.Adj u v) : G.dist x v ≤ G.dist x u + 1 := by
  have htri := SimpleGraph.Connected.dist_triangle hG (u := x) (v := u) (w := v)
  have h1 : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr huv
  omega

/-- Lemma 3.1 (`residual_ge_four`):
If `r = rad(G) ≥ 4` and `Δ(G²) + r = n + 1`, then `γ_c(G) + 2 ≤ b(G)`. -/
theorem residual_ge_four [Nontrivial α] (G : SimpleGraph α)
    (hG : G.Connected) (hr4 : 4 ≤ G.radius.toNat)
    (hres : open scoped Classical in (graphSquare G).maxDegree + G.radius.toNat = Fintype.card α + 1) :
    connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G := by
  classical
  set r := G.radius.toNat with hr_def
  obtain ⟨x, hx⟩ := (graphSquare G).exists_maximal_degree_vertex
  have hdeg_x : (graphSquare G).degree x + r = Fintype.card α + 1 := by rwa [← hx]
  have hecc_ne_top : ∀ v : α, G.eccent v ≠ ⊤ := fun v => by
    have hle : G.eccent v ≤ ((Finset.univ.sup (fun w => G.dist v w) : ℕ) : ℕ∞) := by
      change (⨆ w, G.edist v w) ≤ _
      refine iSup_le fun w => ?_
      rw [← (hG v w).coe_dist_eq_edist]
      exact_mod_cast Finset.le_sup (f := fun z => G.dist v z) (Finset.mem_univ w)
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  have hrv : r ≤ (G.eccent x).toNat :=
    ENat.toNat_le_toNat SimpleGraph.radius_le_eccent (hecc_ne_top x)
  obtain ⟨u0, hu0⟩ := G.exists_edist_eq_eccent_of_finite x
  obtain ⟨p, hp⟩ := (hG x u0).exists_walk_length_eq_dist
  have hp_len : p.length = (G.eccent x).toNat := by
    rw [hp, ← (by rw [← hu0, ← (hG x u0).coe_dist_eq_edist]; simp : G.dist x u0 = (G.eccent x).toNat)]
  -- Far vertices: `{ y | 3 ≤ G.dist x y }` has cardinality EXACTLY `r - 2`.
  let far : Finset α := Finset.univ.filter fun y => 3 ≤ G.dist x y
  have hfar_card : far.card = r - 2 := by
    have hdisj : Disjoint far (insert x ((graphSquare G).neighborFinset x)) := by
      rw [Finset.disjoint_left]
      intro y hy hmem
      have hge3 : 3 ≤ G.dist x y := (Finset.mem_filter.mp hy).2
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hmem
      rcases hmem with rfl | hadj
      · simp at hge3
      · have hle2 : G.dist x y ≤ 2 := by
          have := hadj.2
          rw [← (hG x y).coe_dist_eq_edist] at this
          exact_mod_cast this
        omega
    have hcov : far ∪ insert x ((graphSquare G).neighborFinset x) = Finset.univ := by
      ext y; simp only [Finset.mem_univ, iff_true, Finset.mem_union,
        Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      by_cases hyx : y = x
      · right; left; exact hyx
      · by_cases hge3 : 3 ≤ G.dist x y
        · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge3⟩
        · right; right
          refine ⟨Ne.symm hyx, ?_⟩
          rw [← (hG x y).coe_dist_eq_edist]
          exact_mod_cast (by omega : G.dist x y ≤ 2)
    have hsum := congrArg Finset.card hcov
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
      SimpleGraph.card_neighborFinset_eq_degree, Finset.card_univ] at hsum
    omega
  -- Define `w : ℕ → α` as `p.getVert t`, showing it is the UNIQUE vertex at distance `t` for `3 ≤ t ≤ r`.
  let pathSet : Finset α := (Finset.Icc 3 p.length).image (fun t => p.getVert t)
  have hpath_sub : pathSet ⊆ far := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_Icc] at ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [dist_getVert_eq hG p hp ht.2]
    exact ht.1
  have hpath_card : pathSet.card = p.length - 2 := by
    have hinj : Set.InjOn (fun t => p.getVert t) (Finset.Icc 3 p.length : Set ℕ) := by
      intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
      have h1 := dist_getVert_eq hG p hp hi.2
      have h2 := dist_getVert_eq hG p hp hj.2
      dsimp only at hij; rw [hij] at h1; omega
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  have hle_len := Finset.card_le_card hpath_sub
  have hecc_eq : p.length = r := by omega
  have hfar_eq_path : pathSet = far := Finset.eq_of_subset_of_card_le hpath_sub (by omega)
  let w : ℕ → α := fun t => p.getVert t
  have hw_dist : ∀ t, t ≤ r → G.dist x (w t) = t := fun t ht =>
    dist_getVert_eq hG p hp (by omega)
  have hw_uniq : ∀ (y : α) (t : ℕ), 3 ≤ t → t ≤ r → G.dist x y = t → y = w t := by
    intro y t ht3 htr hdy
    have hy_far : y ∈ far := Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩
    rw [← hfar_eq_path] at hy_far
    obtain ⟨s, hs, hsy⟩ := Finset.mem_image.mp hy_far
    simp only [Finset.mem_Icc] at hs
    have hds := dist_getVert_eq hG p hp hs.2
    rw [hsy] at hds
    have hst : s = t := by omega
    subst hst; exact hsy.symm
  have hdist_le_r : ∀ y : α, G.dist x y ≤ r := by
    intro y
    have h1 : G.edist x y ≤ G.eccent x := le_iSup (fun z => G.edist x z) y
    rw [← (hG x y).coe_dist_eq_edist] at h1
    have h2 := ENat.toNat_le_toNat h1 (hecc_ne_top x)
    simp only [ENat.toNat_natCast] at h2
    omega
  have hw_adj_succ : ∀ t, t < r → G.Adj (w t) (w (t + 1)) := fun t ht =>
    p.adj_getVert_succ (by omega)
  -- Neighbours of `w t` for `4 ≤ t ≤ r` can ONLY be `w (t-1)` or `w (t+1)`.
  have hw_nb : ∀ (t : ℕ) (y : α), 4 ≤ t → t ≤ r → G.Adj (w t) y →
      y = w (t - 1) ∨ (t < r ∧ y = w (t + 1)) := by
    intro t y ht4 htr hadj
    have h1 := dist_adj_le_succ hG (x := x) hadj
    have h2 := dist_adj_le_succ hG (x := x) hadj.symm
    have hdt := hw_dist t htr
    have hdy_le := hdist_le_r y
    have hcases : G.dist x y = t - 1 ∨ G.dist x y = t ∨ (t < r ∧ G.dist x y = t + 1) := by omega
    rcases hcases with hd | hd | ⟨htlt, hd⟩
    · left; exact hw_uniq y (t - 1) (by omega) (by omega) hd
    · exact (hadj.ne (hw_uniq y t (by omega) htr hd).symm).elim
    · right; exact ⟨htlt, hw_uniq y (t + 1) (by omega) (by omega) hd⟩
  -- Define pendant path `P = { w t | 4 ≤ t ≤ r }` and inner graph `G'' = G[V \ P]`.
  let P : Finset α := (Finset.Icc 4 r).image w
  let S : Finset α := Finset.univ \ P
  have hw_inj : Set.InjOn w (Finset.Icc 3 r : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
    have h1 := hw_dist i hi.2; have h2 := hw_dist j hj.2
    rw [hij] at h1; omega
  have hP_card : P.card = r - 3 := by
    have hinj : Set.InjOn w (Finset.Icc 4 r : Set ℕ) :=
      hw_inj.mono (by intro t ht; simp only [Finset.mem_coe, Finset.mem_Icc] at ht ⊢; omega)
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  have hxS : x ∈ S := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    intro hxP
    obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp hxP
    simp only [Finset.mem_Icc] at ht
    have := hw_dist t ht.2; rw [htx, SimpleGraph.dist_self] at this; omega
  have hw3S : w 3 ∈ S := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    obtain ⟨t, ht, ht3⟩ := Finset.mem_image.mp hmem
    simp only [Finset.mem_Icc] at ht
    have := hw_dist t ht.2; rw [ht3, hw_dist 3 (by omega)] at this; omega
  have hx_ne_w3 : x ≠ w 3 := fun h => by
    have := hw_dist 3 (by omega); rw [← h, SimpleGraph.dist_self] at this; omega
  -- `G'' = G.induce S` is connected (every vertex of `S` has distance ≤ 3 from `x` and shortest path stays in `S`).
  let G'' := G.induce (S : Set α)
  have hG''_conn : G''.Connected := by
    have : Nonempty (S : Set α) := ⟨⟨x, hxS⟩⟩
    have hto_x : ∀ y : (S : Set α), G''.Reachable ⟨x, hxS⟩ y := by
      intro y
      have hdy : G.dist x y.val ≤ 3 := by
        by_contra hgt; push Not at hgt
        have hyP : y.val ∈ P := by
          have := hw_uniq y.val (G.dist x y.val) (by omega) (hdist_le_r y.val) rfl
          rw [this]
          exact Finset.mem_image.mpr ⟨G.dist x y.val, Finset.mem_Icc.mpr ⟨by omega, hdist_le_r y.val⟩, rfl⟩
        exact (Finset.mem_sdiff.mp y.property).2 hyP
      obtain ⟨q, hq⟩ := (hG x y.val).exists_walk_length_eq_dist
      have hdist_mem : ∀ {a b : α} (q' : G.Walk a b) (z : α), z ∈ q'.support →
          G.dist a z ≤ q'.length := by
        intro a b q'
        induction q' with
        | nil =>
          intro z hz
          simp only [Walk.support_nil, List.mem_singleton] at hz
          subst hz; simp
        | @cons a₁ b₁ c₁ h1 q'' ih =>
          intro z hz
          simp only [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · simp
          · have hstep := dist_adj_le_succ hG (x := z) h1.symm
            have hih := ih z hz'
            rw [SimpleGraph.dist_comm (u := z) (v := a₁), SimpleGraph.dist_comm (u := z) (v := b₁)] at hstep
            simp only [Walk.length_cons]
            omega
      have hstay : ∀ z ∈ q.support, z ∈ S := by
        intro z hz
        have hdz_le : G.dist x z ≤ 3 := (hdist_mem q z hz).trans (by omega)
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩
        intro hzP
        obtain ⟨t, ht, htz⟩ := Finset.mem_image.mp hzP
        simp only [Finset.mem_Icc] at ht
        have := hw_dist t ht.2; rw [htz] at this; omega
      have hmap : ∀ {a b : α} (q' : G.Walk a b) (hq' : ∀ z ∈ q'.support, z ∈ S),
          G''.Reachable ⟨a, hq' a q'.start_mem_support⟩ ⟨b, hq' b q'.end_mem_support⟩ := by
        intro a b q'
        induction q' with
        | nil => intro _; exact Reachable.refl _
        | @cons a₁ b₁ c₁ h1 q'' ih =>
          intro hq'
          have hq'' : ∀ z ∈ q''.support, z ∈ S := fun z hz => hq' z (List.mem_cons_of_mem _ hz)
          exact (show G''.Adj ⟨a₁, hq' a₁ (List.mem_cons_self ..)⟩
            ⟨b₁, hq'' b₁ q''.start_mem_support⟩ from h1).reachable.trans (ih hq'')
      exact hmap q hstay
    exact ⟨fun a b => (hto_x a).symm.trans (hto_x b)⟩
  have hS_ge2 : 2 ≤ S.card := by
    have : ({x, w 3} : Finset α) ⊆ S := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    calc
      2 = ({x, w 3} : Finset α).card := (Finset.card_pair hx_ne_w3).symm
      _ ≤ S.card := Finset.card_le_card this
  -- Apply `rooted_lemma` to `G''` rooted at `w 3`.
  obtain ⟨Dsub, hDsub, hw3Dsub, hDsub_bip⟩ :=
    rooted_lemma S.card (Fintype.card_coe S) hS_ge2 G'' hG''_conn ⟨w 3, hw3S⟩
  -- Build CDS `D := D'' ∪ { w t | 4 ≤ t ≤ r - 1 }` of `G`.
  let P_int : Finset α := (Finset.Icc 4 (r - 1)).image w
  let D : Finset α := Dsub.image Subtype.val ∪ P_int
  have hP_int_card : P_int.card = r - 4 := by
    have hinj : Set.InjOn w (Finset.Icc 4 (r - 1) : Set ℕ) :=
      hw_inj.mono (by intro t ht; simp only [Finset.mem_coe, Finset.mem_Icc] at ht ⊢; omega)
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  have hw3_in_D : w 3 ∈ D := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨⟨w 3, hw3S⟩, hw3Dsub, rfl⟩)
  have hD_conn : (G.induce (D : Set α)).Connected := by
    have : Nonempty (D : Set α) := ⟨⟨w 3, hw3_in_D⟩⟩
    have hDsub_to_w3 : ∀ (a : α) (ha : a ∈ Dsub.image Subtype.val),
        (G.induce (D : Set α)).Reachable ⟨a, Finset.mem_union_left _ ha⟩ ⟨w 3, hw3_in_D⟩ := by
      intro a ha
      obtain ⟨as, has, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q⟩ := hDsub.1 ⟨as, has⟩ ⟨⟨w 3, hw3S⟩, hw3Dsub⟩
      have hmap : ∀ {u v : (Dsub : Set (S : Set α))} (q' : (G''.induce (Dsub : Set (S : Set α))).Walk u v),
          (G.induce (D : Set α)).Reachable
            ⟨u.val.val, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩)⟩
            ⟨v.val.val, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v.val, v.property, rfl⟩)⟩ := by
        intro u v q'
        induction q' with
        | nil => exact Reachable.refl _
        | @cons u₁ v₁ w₁ h1 _ ih =>
          have hadj : (G.induce (D : Set α)).Adj
              ⟨u₁.val.val, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u₁.val, u₁.property, rfl⟩)⟩
              ⟨v₁.val.val, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v₁.val, v₁.property, rfl⟩)⟩ := h1
          exact hadj.reachable.trans ih
      exact hmap q
    have hP_to_w3 : ∀ (k : ℕ) (hk3 : 3 ≤ k) (hkr : k ≤ r - 1) (hk : w k ∈ D),
        (G.induce (D : Set α)).Reachable ⟨w k, hk⟩ ⟨w 3, hw3_in_D⟩ := by
      intro k
      induction k with
      | zero => intro hk3; omega
      | succ m ih =>
        intro hk3 hkr hk
        by_cases h3 : m + 1 = 3
        · have heq : (⟨w (m + 1), hk⟩ : (D : Set α)) = ⟨w 3, hw3_in_D⟩ := Subtype.ext (by dsimp; rw [h3])
          rw [heq]
        · have hprev_mem : w m ∈ D := by
            by_cases hm3 : m = 3
            · rw [hm3]; exact hw3_in_D
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
          have hstep : (G.induce (D : Set α)).Adj ⟨w (m + 1), hk⟩ ⟨w m, hprev_mem⟩ :=
            (hw_adj_succ m (by omega)).symm
          exact hstep.reachable.trans (ih (by omega) (by omega) hprev_mem)
    have hto_w3 : ∀ z : (D : Set α), (G.induce (D : Set α)).Reachable z ⟨w 3, hw3_in_D⟩ := by
      intro z
      rcases Finset.mem_union.mp z.property with hz1 | hz2
      · exact hDsub_to_w3 z.val hz1
      · obtain ⟨t, ht, htz⟩ := Finset.mem_image.mp hz2
        simp only [Finset.mem_Icc] at ht
        have hwt : w t ∈ D := htz.symm ▸ z.property
        have hreach := hP_to_w3 t (by omega) ht.2 hwt
        have heq : z = ⟨w t, hwt⟩ := Subtype.ext htz.symm
        rw [heq]; exact hreach
    exact ⟨fun a b => (hto_w3 a).trans (hto_w3 b).symm⟩
  have hD_dom : ∀ z : α, z ∈ D ∨ ∃ u ∈ D, G.Adj u z := by
    intro z
    by_cases hzS : z ∈ S
    · rcases hDsub.2 ⟨z, hzS⟩ with hmem | ⟨u, hu, hadj⟩
      · left; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨z, hzS⟩, hmem, rfl⟩)
      · right; exact ⟨u.val, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩), hadj⟩
    · have hzP : z ∈ P := by
        by_contra hnot; exact hzS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnot⟩)
      obtain ⟨t, ht, htz⟩ := Finset.mem_image.mp hzP
      simp only [Finset.mem_Icc] at ht
      by_cases htr : t = r
      · right
        have hprev_mem : w (r - 1) ∈ D := by
          by_cases h4 : r = 4
          · rw [show r - 1 = 3 by omega]; exact hw3_in_D
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
        refine ⟨w (r - 1), hprev_mem, ?_⟩
        rw [← htz, htr]
        have := hw_adj_succ (r - 1) (by omega)
        rwa [show r - 1 + 1 = r by omega] at this
      · left
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht.1, by omega⟩, htz⟩)
  -- Bipartite lower bound: `U'' ∪ P` is induced bipartite of size `b(G'') + (r - 3)`.
  obtain ⟨Usub, hUsub_bip, hUsub_card⟩ := exists_largestBip G''
  have hU_bip_val : (G.induce ((Usub.image Subtype.val : Finset α) : Set α)).IsBipartite := by
    obtain ⟨cU⟩ := hUsub_bip
    let lift : ((Usub.image Subtype.val : Finset α) : Set α) → (Usub : Set (S : Set α)) := fun z =>
      have hz := Finset.mem_image.mp z.property
      ⟨hz.choose, hz.choose_spec.1⟩
    have hval : ∀ z, (lift z).val.val = z.val := fun z => (Finset.mem_image.mp z.property).choose_spec.2
    refine ⟨Coloring.mk (fun z => cU (lift z)) fun hab => cU.valid ?_⟩
    change G.Adj (lift _).val.val (lift _).val.val; rwa [hval, hval]
  obtain ⟨cU⟩ := hU_bip_val
  let col3 : Fin 2 := if h : w 3 ∈ Usub.image Subtype.val then cU ⟨w 3, h⟩ else 0
  let U : Finset α := Usub.image Subtype.val ∪ P
  have hU_bip : (G.induce (U : Set α)).IsBipartite := by
    let pathCol : α → Fin 2 := fun z =>
      if hzP : z ∈ P then
        let t := (Finset.mem_image.mp hzP).choose
        if (t - 3) % 2 = 1 then col3 + 1 else col3
      else 0
    have hpathCol_eq : ∀ (t : ℕ) (ht : 4 ≤ t ∧ t ≤ r),
        pathCol (w t) = if (t - 3) % 2 = 1 then col3 + 1 else col3 := by
      intro t ht
      have hmem : w t ∈ P := Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ht, rfl⟩
      simp only [pathCol, hmem, ↓reduceDIte]
      have hs := (Finset.mem_image.mp hmem).choose_spec
      have ht_eq : (Finset.mem_image.mp hmem).choose = t := by
        apply hw_inj
        · simp only [Finset.mem_coe, Finset.mem_Icc] at hs ⊢
          omega
        · simp only [Finset.mem_coe, Finset.mem_Icc]; omega
        · exact hs.2
      rw [ht_eq]
    refine ⟨Coloring.mk (fun z =>
      if hzU : z.val ∈ Usub.image Subtype.val then cU ⟨z.val, hzU⟩ else pathCol z.val) ?_⟩
    intro a b hab
    by_cases ha : a.val ∈ Usub.image Subtype.val
    · by_cases hb : b.val ∈ Usub.image Subtype.val
      · simp only [ha, hb, ↓reduceDIte]
        exact cU.valid (show (G.induce ((Usub.image Subtype.val : Finset α) : Set α)).Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ from hab)
      · have hbP : b.val ∈ P := (Finset.mem_union.mp b.property).resolve_left hb
        obtain ⟨t, ht, htb⟩ := Finset.mem_image.mp hbP
        simp only [Finset.mem_Icc] at ht
        have hnb := hw_nb t a.val ht.1 ht.2 (htb ▸ hab.symm)
        have haS : a.val ∈ S := by
          obtain ⟨as, _, h⟩ := Finset.mem_image.mp ha; exact h ▸ as.property
        have ha_eq : a.val = w 3 := by
          rcases hnb with h1 | ⟨htlt, h2⟩
          · by_cases h4 : t = 4
            · subst h4; exact h1
            · exfalso
              exact (Finset.mem_sdiff.mp haS).2 (h1 ▸ Finset.mem_image.mpr ⟨t - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
          · exfalso
            exact (Finset.mem_sdiff.mp haS).2 (h2 ▸ Finset.mem_image.mpr ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
        have ht4 : t = 4 := by
          rcases hnb with h1 | ⟨htlt, h2⟩
          · have := hw_dist (t - 1) (by omega); rw [← h1, ha_eq, hw_dist 3 (by omega)] at this; omega
          · have := hw_dist (t + 1) (by omega); rw [← h2, ha_eq, hw_dist 3 (by omega)] at this; omega
        simp only [ha, hb, ↓reduceDIte]
        have hcol_a : cU ⟨a.val, ha⟩ = col3 := by
          have hw3U : w 3 ∈ Usub.image Subtype.val := ha_eq ▸ ha
          simp only [col3, hw3U, ↓reduceDIte]
          congr 1; exact Subtype.ext ha_eq
        rw [hcol_a, ← htb, ht4, hpathCol_eq 4 ⟨by omega, by omega⟩]
        simp
    · by_cases hb : b.val ∈ Usub.image Subtype.val
      · have haP : a.val ∈ P := (Finset.mem_union.mp a.property).resolve_left ha
        obtain ⟨t, ht, hta⟩ := Finset.mem_image.mp haP
        simp only [Finset.mem_Icc] at ht
        have hnb := hw_nb t b.val ht.1 ht.2 (hta ▸ hab)
        have hbS : b.val ∈ S := by
          obtain ⟨bs, _, h⟩ := Finset.mem_image.mp hb; exact h ▸ bs.property
        have hb_eq : b.val = w 3 := by
          rcases hnb with h1 | ⟨htlt, h2⟩
          · by_cases h4 : t = 4
            · subst h4; exact h1
            · exfalso
              exact (Finset.mem_sdiff.mp hbS).2 (h1 ▸ Finset.mem_image.mpr ⟨t - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
          · exfalso
            exact (Finset.mem_sdiff.mp hbS).2 (h2 ▸ Finset.mem_image.mpr ⟨t + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
        have ht4 : t = 4 := by
          rcases hnb with h1 | ⟨htlt, h2⟩
          · have := hw_dist (t - 1) (by omega); rw [← h1, hb_eq, hw_dist 3 (by omega)] at this; omega
          · have := hw_dist (t + 1) (by omega); rw [← h2, hb_eq, hw_dist 3 (by omega)] at this; omega
        simp only [ha, hb, ↓reduceDIte]
        have hcol_b : cU ⟨b.val, hb⟩ = col3 := by
          have hw3U : w 3 ∈ Usub.image Subtype.val := hb_eq ▸ hb
          simp only [col3, hw3U, ↓reduceDIte]
          congr 1; exact Subtype.ext hb_eq
        rw [hcol_b, ← hta, ht4, hpathCol_eq 4 ⟨by omega, by omega⟩]
        simp
      · have haP : a.val ∈ P := (Finset.mem_union.mp a.property).resolve_left ha
        have hbP : b.val ∈ P := (Finset.mem_union.mp b.property).resolve_left hb
        obtain ⟨ta, hta, haeq⟩ := Finset.mem_image.mp haP
        obtain ⟨tb, htb, hbeq⟩ := Finset.mem_image.mp hbP
        simp only [Finset.mem_Icc] at hta htb
        have hnb := hw_nb ta b.val hta.1 hta.2 (haeq ▸ hab)
        have hdiff : tb = ta - 1 ∨ tb = ta + 1 := by
          rcases hnb with h1 | ⟨_, h2⟩
          · left; apply hw_inj
            · simp only [Finset.mem_coe, Finset.mem_Icc]; omega
            · simp only [Finset.mem_coe, Finset.mem_Icc]; omega
            · exact hbeq.trans h1
          · right; apply hw_inj
            · simp only [Finset.mem_coe, Finset.mem_Icc]; omega
            · simp only [Finset.mem_coe, Finset.mem_Icc]; omega
            · exact hbeq.trans h2
        simp only [ha, hb, ↓reduceDIte]
        rw [← haeq, ← hbeq, hpathCol_eq ta hta, hpathCol_eq tb htb]
        rcases hdiff with h | h <;> subst h
        · by_cases hp : (ta - 3) % 2 = 1
          · have hp2 : (ta - 1 - 3) % 2 = 0 := by omega
            simp [hp, hp2]
          · have hp2 : (ta - 1 - 3) % 2 = 1 := by omega
            simp [hp, hp2]
        · by_cases hp : (ta - 3) % 2 = 1
          · have hp2 : (ta + 1 - 3) % 2 = 0 := by omega
            simp [hp, hp2]; omega
          · have hp2 : (ta + 1 - 3) % 2 = 1 := by omega
            simp [hp, hp2]; omega
  have hdisj_UP : Disjoint (Usub.image Subtype.val) P := by
    rw [Finset.disjoint_left]
    intro z hzU hzP
    obtain ⟨zs, _, h⟩ := Finset.mem_image.mp hzU
    exact (Finset.mem_sdiff.mp (h ▸ zs.property)).2 hzP
  have hU_card : U.card = largestInducedBipartiteSubgraphSize G'' + (r - 3) := by
    rw [Finset.card_union_of_disjoint hdisj_UP, Finset.card_image_of_injective _ Subtype.val_injective,
      hUsub_card, hP_card]
  have hU_le_b : U.card ≤ largestInducedBipartiteSubgraphSize G := card_le_largestBip G U hU_bip
  have hD_le : D.card ≤ Dsub.card + (r - 4) := by
    calc
      D.card ≤ (Dsub.image Subtype.val).card + P_int.card := Finset.card_union_le _ _
      _ = Dsub.card + (r - 4) := by rw [Finset.card_image_of_injective _ Subtype.val_injective, hP_int_card]
  have hγ : connDomNumber G ≤ D.card := connDomNumber_le_card G ⟨hD_conn, hD_dom⟩
  omega

/-- WOWII Conjecture 183 holds for ALL finite connected graphs with `rad(G) ≠ 3`!
(Covers `r ≤ 2`, all even `r`, all non-residual `r`, AND all residual odd `r ≥ 5`.) -/
theorem conjecture183_of_radius_ne_three [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) (hr3 : G.radius.toNat ≠ 3) :
    open scoped Classical in
    ((graphSquare G).maxDegree : ℝ) + 2 * (graphSquare G).radius.toNat ≤ Ls G + b G := by
  classical
  by_cases hres : 3 ≤ G.radius.toNat ∧ G.radius.toNat % 2 = 1 ∧
      (graphSquare G).maxDegree + G.radius.toNat = Fintype.card α + 1
  · have h3 : 3 ≤ Fintype.card α := by
      have := maxDegree_graphSquare_lt G; omega
    have hF1 := Ls_add_connDomNumber_eq G hG h3
    have hR := radius_graphSquare hG
    have hB : connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G :=
      residual_ge_four G hG (by omega) hres.2.2
    have hnat : (graphSquare G).maxDegree + 2 * (graphSquare G).radius.toNat ≤ Fintype.card α + 2 := by
      rw [hR]; omega
    have hnat_r : ((graphSquare G).maxDegree : ℝ) + 2 * ((graphSquare G).radius.toNat : ℝ) ≤
        (Fintype.card α : ℝ) + 2 := by exact_mod_cast hnat
    have hB_r : (connDomNumber G : ℝ) + 2 ≤ b G := by unfold b; exact_mod_cast hB
    linarith
  · exact conjecture183_nonresidual G hG hres

end ResidualGeFour

section TwoRemovalAndClaw

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
private lemma isBipartite_image_val_p4
    {G : SimpleGraph α} {S : Finset α} (Usub : Finset (S : Set α))
    (hU : ((G.induce (S : Set α)).induce (Usub : Set (S : Set α))).IsBipartite) :
    (G.induce ((Usub.image Subtype.val : Finset α) : Set α)).IsBipartite := by
  classical
  obtain ⟨c⟩ := hU
  let lift : ((Usub.image Subtype.val : Finset α) : Set α) → (Usub : Set (S : Set α)) := fun x =>
    have hx := Finset.mem_image.mp x.property
    ⟨hx.choose, hx.choose_spec.1⟩
  have hval : ∀ x, (lift x).val.val = x.val := fun x => (Finset.mem_image.mp x.property).choose_spec.2
  refine ⟨Coloring.mk (fun x => c (lift x)) ?_⟩
  intro a b hab
  apply c.valid
  change G.Adj (lift a).val.val (lift b).val.val
  rw [hval, hval]
  exact hab

/-- Lemma 4.1 (`two_removal`):
If `B' ⊆ B` with `|B'| + 2 ≤ |B|`, `G[B]` bipartite, `G[B']` connected and nonempty,
and `B'` dominates `B` and `N_B`, then `γ_c(G) + 2 ≤ b(G)`. -/
theorem two_removal [Nontrivial α] (G : SimpleGraph α) (hG : G.Connected)
    (B B' : Finset α) (hB_sub : B' ⊆ B) (hB_card : B'.card + 2 ≤ B.card)
    (hB_bip : (G.induce (B : Set α)).IsBipartite)
    (hB'_conn : (G.induce (B' : Set α)).Connected)
    (hB'_ne : B'.Nonempty)
    (hB'_dom_B : ∀ u ∈ B, u ∈ B' ∨ ∃ v ∈ B', G.Adj v u)
    (hB'_dom_NB : ∀ y : α, y ∉ B → (∃ u ∈ B, G.Adj u y) → ∃ v ∈ B', G.Adj v y) :
    connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G := by
  classical
  obtain ⟨cB⟩ := hB_bip
  obtain ⟨w, hwB'⟩ := hB'_ne
  have hwB : w ∈ B := hB_sub hwB'
  let NB : Finset α := Finset.univ.filter fun y => y ∉ B ∧ ∃ u ∈ B, G.Adj u y
  let R : Finset α := Finset.univ \ (B ∪ NB)
  have hNB_nb_B' : ∀ y ∈ NB, ∃ v ∈ B', G.Adj v y := by
    intro y hy
    have h := (Finset.mem_filter.mp hy).2
    exact hB'_dom_NB y h.1 h.2
  let GR : SimpleGraph R := G.induce (R : Set α)
  let comps : Finset GR.ConnectedComponent := Finset.univ
  have hR_no_B : ∀ (r : α), r ∈ R → ∀ u ∈ B, ¬ G.Adj u r := by
    intro r hr u hu hadj
    have hnot : r ∉ B ∪ NB := (Finset.mem_sdiff.mp hr).2
    apply hnot
    refine Finset.mem_union_right B ?_
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun hrB => hnot (Finset.mem_union_left NB hrB), ⟨u, hu, hadj⟩⟩
  have hcomp_data : ∀ C : GR.ConnectedComponent,
      ∃ (D_C : Finset α) (y_C : α) (U_C : Finset α),
        y_C ∈ NB ∧
        (∀ x ∈ D_C, ∃ r : R, r ∈ C.supp ∧ r.val = x) ∧
        (∀ x ∈ U_C, ∃ r : R, r ∈ C.supp ∧ r.val = x) ∧
        (G.induce (U_C : Set α)).IsBipartite ∧
        D_C.card + 1 ≤ U_C.card ∧
        (∀ (z : α) (hzR : z ∈ R), (⟨z, hzR⟩ : R) ∈ C.supp → z ∈ D_C ∨ z = y_C ∨ ∃ u ∈ insert y_C D_C, G.Adj u z) ∧
        (D_C = ∅ ∨ ∃ r ∈ D_C, G.Adj y_C r ∧ (G.induce (D_C : Set α)).Connected) := by
    intro C
    let Cset : Finset α := C.supp.toFinset.image Subtype.val
    obtain ⟨r0, hr0⟩ := C.nonempty_supp
    obtain ⟨p⟩ := hG r0.val w
    have hex_exit : ∀ {a b : α} (q : G.Walk a b), a ∈ Cset → b ∉ Cset →
        ∃ r ∈ Cset, ∃ y ∉ Cset, G.Adj r y := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact (hb ha).elim
      | @cons a₁ b₁ c₁ h1 q ih =>
        intro ha hc
        by_cases hb : b₁ ∈ Cset
        · exact ih hb hc
        · exact ⟨a₁, ha, b₁, hb, h1⟩
    have hr0_mem : r0.val ∈ Cset := Finset.mem_image.mpr ⟨r0, Set.mem_toFinset.mpr hr0, rfl⟩
    have hw_not_C : w ∉ Cset := by
      intro hwC
      obtain ⟨x, _, hxw⟩ := Finset.mem_image.mp hwC
      have hxR : w ∈ R := hxw ▸ x.property
      exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_left NB hwB)
    obtain ⟨rC, hrC_mem, yC, hyC_notC, hrc_yc⟩ := hex_exit p hr0_mem hw_not_C
    obtain ⟨rC_sub, hrC_supp, hrC_eq⟩ := Finset.mem_image.mp hrC_mem
    have hyC_NB : yC ∈ NB := by
      by_contra hnotNB
      by_cases hyB : yC ∈ B
      · exact hR_no_B rC (hrC_eq ▸ rC_sub.property) yC hyB hrc_yc.symm
      · have hyR : yC ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ yC, by simp [hyB, hnotNB]⟩
        have hreach : GR.Reachable rC_sub ⟨yC, hyR⟩ :=
          (show GR.Adj rC_sub ⟨yC, hyR⟩ from by change G.Adj rC_sub.val yC; rwa [hrC_eq]).reachable
        have hy_supp : (⟨yC, hyR⟩ : R) ∈ C.supp := by
          have := ConnectedComponent.sound hreach
          change GR.connectedComponentMk ⟨yC, hyR⟩ = C
          rw [← this]; exact Set.mem_toFinset.mp hrC_supp
        exact hyC_notC (Finset.mem_image.mpr ⟨⟨yC, hyR⟩, Set.mem_toFinset.mpr hy_supp, rfl⟩)
    let GC := G.induce (Cset : Set α)
    have hCset_pos : 1 ≤ Cset.card := Finset.card_pos.mpr ⟨rC, hrC_mem⟩
    by_cases hc1 : Cset.card = 1
    · refine ⟨∅, yC, {rC}, hyC_NB, fun _ hx => (Finset.notMem_empty _ hx).elim, ?_, ?_, by simp, ?_, Or.inl rfl⟩
      · intro x hx; simp only [Finset.mem_singleton] at hx; rw [hx]
        exact ⟨rC_sub, Set.mem_toFinset.mp hrC_supp, hrC_eq⟩
      · refine ⟨Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
        intro a b hab
        have ha : a.val = rC := by simpa using a.property
        have hb : b.val = rC := by simpa using b.property
        exact (hab.ne (Subtype.ext (ha.trans hb.symm))).elim
      · intro z hzR hz_supp
        have hz_C : z ∈ Cset := Finset.mem_image.mpr ⟨⟨z, hzR⟩, Set.mem_toFinset.mpr hz_supp, rfl⟩
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
        have hz_eq : z = rC := by rw [ha] at hz_C hrC_mem; simp at hz_C hrC_mem; exact hz_C.trans hrC_mem.symm
        exact Or.inr (Or.inr ⟨yC, by simp, hz_eq ▸ hrc_yc.symm⟩)
    · have hCset_ge2 : 2 ≤ Cset.card := by omega
      have hGC_conn : GC.Connected := by
        have : Nonempty (Cset : Set α) := ⟨⟨rC, hrC_mem⟩⟩
        refine ⟨fun x y => ?_⟩
        obtain ⟨a, ha_supp, ha_eq⟩ := Finset.mem_image.mp x.property
        obtain ⟨b, hb_supp, hb_eq⟩ := Finset.mem_image.mp y.property
        have hreach : GR.Reachable a b :=
          ConnectedComponent.exact ((Set.mem_toFinset.mp ha_supp).trans (Set.mem_toFinset.mp hb_supp).symm)
        obtain ⟨q⟩ := hreach
        have hmap : ∀ {u v : R} (q' : GR.Walk u v) (hu : u ∈ C.supp) (hv : v ∈ C.supp),
            GC.Reachable
              ⟨u.val, Finset.mem_image.mpr ⟨u, Set.mem_toFinset.mpr hu, rfl⟩⟩
              ⟨v.val, Finset.mem_image.mpr ⟨v, Set.mem_toFinset.mpr hv, rfl⟩⟩ := by
          intro u v q'
          induction q' with
          | nil => intro _ _; exact Reachable.refl _
          | @cons u₁ v₁ w₁ h1 q'' ih' =>
            intro hu hw
            have hv : v₁ ∈ C.supp := by
              change GR.connectedComponentMk v₁ = C
              rw [← ConnectedComponent.sound h1.reachable]; exact hu
            have hstep : GC.Adj
                ⟨u₁.val, Finset.mem_image.mpr ⟨u₁, Set.mem_toFinset.mpr hu, rfl⟩⟩
                ⟨v₁.val, Finset.mem_image.mpr ⟨v₁, Set.mem_toFinset.mpr hv, rfl⟩⟩ := h1
            exact hstep.reachable.trans (ih' hv hw)
        have hr := hmap q (by simpa using ha_supp) (by simpa using hb_supp)
        convert hr using 1 <;> apply Subtype.ext <;> simp [ha_eq, hb_eq]
      obtain ⟨Dsub, hDsub, hrC_in, hDsub_bip⟩ :=
        rooted_lemma Cset.card (Fintype.card_coe Cset) hCset_ge2 GC hGC_conn ⟨rC, hrC_mem⟩
      obtain ⟨Usub, hUsub_bip, hUsub_card⟩ := exists_largestBip GC
      let D_C : Finset α := Dsub.image Subtype.val
      let U_C : Finset α := Usub.image Subtype.val
      refine ⟨D_C, yC, U_C, hyC_NB, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨a, ha_supp, ha_eq⟩ := Finset.mem_image.mp z.property
        exact ⟨a, Set.mem_toFinset.mp ha_supp, ha_eq⟩
      · intro x hx
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨a, ha_supp, ha_eq⟩ := Finset.mem_image.mp z.property
        exact ⟨a, Set.mem_toFinset.mp ha_supp, ha_eq⟩
      · exact isBipartite_image_val_p4 Usub hUsub_bip
      · have h1 : D_C.card = Dsub.card := Finset.card_image_of_injective _ Subtype.val_injective
        have h2 : U_C.card = Usub.card := Finset.card_image_of_injective _ Subtype.val_injective
        rw [h1, h2, hUsub_card]
        exact hDsub_bip
      · intro z hzR hz_supp
        have hz_C : z ∈ Cset := Finset.mem_image.mpr ⟨⟨z, hzR⟩, Set.mem_toFinset.mpr hz_supp, rfl⟩
        rcases hDsub.2 ⟨z, hz_C⟩ with hmem | ⟨u, hu, hadj⟩
        · left; exact Finset.mem_image.mpr ⟨⟨z, hz_C⟩, hmem, rfl⟩
        · right; right
          exact ⟨u.val, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, rfl⟩), hadj⟩
      · right
        refine ⟨rC, Finset.mem_image.mpr ⟨⟨rC, hrC_mem⟩, hrC_in, rfl⟩, hrc_yc.symm, ?_⟩
        have : Nonempty (D_C : Set α) := ⟨⟨rC, Finset.mem_image.mpr ⟨⟨rC, hrC_mem⟩, hrC_in, rfl⟩⟩⟩
        refine ⟨fun x y => ?_⟩
        obtain ⟨a, haD, ha_eq⟩ := Finset.mem_image.mp x.property
        obtain ⟨b, hbD, hb_eq⟩ := Finset.mem_image.mp y.property
        obtain ⟨q⟩ := hDsub.1 ⟨a, haD⟩ ⟨b, hbD⟩
        have hmap : ∀ {u v : (Dsub : Set (Cset : Set α))} (q' : (GC.induce (Dsub : Set (Cset : Set α))).Walk u v),
            (G.induce (D_C : Set α)).Reachable
              ⟨u.val.val, Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩⟩
              ⟨v.val.val, Finset.mem_image.mpr ⟨v.val, v.property, rfl⟩⟩ := by
          intro u v q'
          induction q' with
          | nil => exact Reachable.refl _
          | @cons u₁ v₁ w₁ h1 _ ih' =>
            exact (show (G.induce (D_C : Set α)).Adj
              ⟨u₁.val.val, Finset.mem_image.mpr ⟨u₁.val, u₁.property, rfl⟩⟩
              ⟨v₁.val.val, Finset.mem_image.mpr ⟨v₁.val, v₁.property, rfl⟩⟩ from h1).reachable.trans ih'
        have hr := hmap q
        convert hr using 1 <;> apply Subtype.ext <;> simp [ha_eq, hb_eq]
  choose DC yC UC hyC_NB hDC_sub hUC_sub hUC_bip hDC_le_UC hDC_dom hDC_conn using hcomp_data
  let D : Finset α := B' ∪ comps.biUnion (fun C => insert (yC C) (DC C))
  let U : Finset α := B ∪ comps.biUnion UC
  have hwD : w ∈ D := Finset.mem_union_left _ hwB'
  have hD_conn : (G.induce (D : Set α)).Connected := by
    have : Nonempty (D : Set α) := ⟨⟨w, hwD⟩⟩
    have hB'_reach : ∀ (x : α) (hx : x ∈ B'),
        (G.induce (D : Set α)).Reachable ⟨x, Finset.mem_union_left _ hx⟩ ⟨w, hwD⟩ := by
      intro x hx
      obtain ⟨q⟩ := hB'_conn ⟨x, hx⟩ ⟨w, hwB'⟩
      have hmap : ∀ {a b : (B' : Set α)} (q' : (G.induce (B' : Set α)).Walk a b),
          (G.induce (D : Set α)).Reachable
            ⟨a.val, Finset.mem_union_left _ a.property⟩ ⟨b.val, Finset.mem_union_left _ b.property⟩ := by
        intro a b q'
        induction q' with
        | nil => exact Reachable.refl _
        | @cons a₁ b₁ c₁ h1 _ ih' =>
          exact (show (G.induce (D : Set α)).Adj
            ⟨a₁.val, Finset.mem_union_left _ a₁.property⟩
            ⟨b₁.val, Finset.mem_union_left _ b₁.property⟩ from h1).reachable.trans ih'
      exact hmap q
    have hto_w : ∀ x : (D : Set α), (G.induce (D : Set α)).Reachable x ⟨w, hwD⟩ := by
      intro x
      rcases Finset.mem_union.mp x.property with hxB' | hxC
      · exact hB'_reach x.val hxB'
      · obtain ⟨C, _, hx_in⟩ := Finset.mem_biUnion.mp hxC
        obtain ⟨u, huB', hu_y⟩ := hNB_nb_B' (yC C) (hyC_NB C)
        have hy_mem : yC C ∈ D := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_insert_self _ _⟩)
        have hy_to_w : (G.induce (D : Set α)).Reachable ⟨yC C, hy_mem⟩ ⟨w, hwD⟩ :=
          (show (G.induce (D : Set α)).Adj ⟨yC C, hy_mem⟩ ⟨u, Finset.mem_union_left _ huB'⟩ from
            hu_y.symm).reachable.trans (hB'_reach u huB')
        rcases Finset.mem_insert.mp hx_in with hxy | hxDC
        · exact (show x = ⟨yC C, hy_mem⟩ from Subtype.ext hxy) ▸ hy_to_w
        · rcases hDC_conn C with hempty | ⟨r, hrDC, hyr, hconnC⟩
          · rw [hempty] at hxDC; exact (Finset.notMem_empty _ hxDC).elim
          · obtain ⟨q⟩ := hconnC ⟨x.val, hxDC⟩ ⟨r, hrDC⟩
            have hmap : ∀ {a b : (DC C : Set α)} (q' : (G.induce (DC C : Set α)).Walk a b),
                (G.induce (D : Set α)).Reachable
                  ⟨a.val, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_insert_of_mem a.property⟩)⟩
                  ⟨b.val, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_insert_of_mem b.property⟩)⟩ := by
              intro a b q'
              induction q' with
              | nil => exact Reachable.refl _
              | @cons a₁ b₁ c₁ h1 _ ih' =>
                exact (show (G.induce (D : Set α)).Adj
                  ⟨a₁.val, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_insert_of_mem a₁.property⟩)⟩
                  ⟨b₁.val, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_insert_of_mem b₁.property⟩)⟩
                  from h1).reachable.trans ih'
            have hr_to_y : (G.induce (D : Set α)).Reachable
                ⟨r, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_insert_of_mem hrDC⟩)⟩
                ⟨yC C, hy_mem⟩ :=
              (show (G.induce (D : Set α)).Adj
                ⟨r, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_insert_of_mem hrDC⟩)⟩
                ⟨yC C, hy_mem⟩ from hyr.symm).reachable
            exact (hmap q).trans (hr_to_y.trans hy_to_w)
    exact ⟨fun x y => (hto_w x).trans (hto_w y).symm⟩
  have hD_dom : ∀ z : α, z ∈ D ∨ ∃ u ∈ D, G.Adj u z := by
    intro z
    by_cases hzB : z ∈ B
    · rcases hB'_dom_B z hzB with hzB' | ⟨v, hvB', hvz⟩
      · exact Or.inl (Finset.mem_union_left _ hzB')
      · exact Or.inr ⟨v, Finset.mem_union_left _ hvB', hvz⟩
    · by_cases hzNB : z ∈ NB
      · obtain ⟨u, huB', huz⟩ := hNB_nb_B' z hzNB
        exact Or.inr ⟨u, Finset.mem_union_left _ huB', huz⟩
      · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzB, hzNB]⟩
        let C := GR.connectedComponentMk ⟨z, hzR⟩
        have hz_supp : (⟨z, hzR⟩ : R) ∈ C.supp := rfl
        rcases hDC_dom C z hzR hz_supp with hmem | hy | ⟨u, hu, huz⟩
        · exact Or.inl (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, Finset.mem_insert_of_mem hmem⟩))
        · exact Or.inl (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, hy ▸ Finset.mem_insert_self _ _⟩))
        · exact Or.inr ⟨u, Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, hu⟩), huz⟩
  have hU_bip : (G.induce (U : Set α)).IsBipartite := by
    have hcol : ∀ C : GR.ConnectedComponent, (G.induce (UC C : Set α)).Coloring (Fin 2) :=
      fun C => (hUC_bip C).some
    have hmem_comp : ∀ (x : α) (hx : x ∈ comps.biUnion UC),
        ∃ C : GR.ConnectedComponent, x ∈ UC C := by
      intro x hx
      obtain ⟨C, _, h⟩ := Finset.mem_biUnion.mp hx
      exact ⟨C, h⟩
    refine ⟨Coloring.mk (fun x =>
      if hxB : x.val ∈ B then cB ⟨x.val, hxB⟩
      else
        let hxC : x.val ∈ comps.biUnion UC := (Finset.mem_union.mp x.property).resolve_left hxB
        let C := (hmem_comp x.val hxC).choose
        hcol C ⟨x.val, (hmem_comp x.val hxC).choose_spec⟩) ?_⟩
    intro a b hab
    by_cases haB : a.val ∈ B
    · by_cases hbB : b.val ∈ B
      · simp only [haB, hbB, ↓reduceDIte]
        exact cB.valid (show (G.induce (B : Set α)).Adj ⟨a.val, haB⟩ ⟨b.val, hbB⟩ from hab)
      · have hbC := (Finset.mem_union.mp b.property).resolve_left hbB
        obtain ⟨C, hC⟩ := hmem_comp b.val hbC
        obtain ⟨r, _, hr_eq⟩ := hUC_sub C b.val hC
        exact (hR_no_B b.val (hr_eq ▸ r.property) a.val haB hab).elim
    · by_cases hbB : b.val ∈ B
      · have haC := (Finset.mem_union.mp a.property).resolve_left haB
        obtain ⟨C, hC⟩ := hmem_comp a.val haC
        obtain ⟨r, _, hr_eq⟩ := hUC_sub C a.val hC
        exact (hR_no_B a.val (hr_eq ▸ r.property) b.val hbB hab.symm).elim
      · have haC := (Finset.mem_union.mp a.property).resolve_left haB
        have hbC := (Finset.mem_union.mp b.property).resolve_left hbB
        let Ca := (hmem_comp a.val haC).choose
        let Cb := (hmem_comp b.val hbC).choose
        have ha_in : a.val ∈ UC Ca := (hmem_comp a.val haC).choose_spec
        have hb_in : b.val ∈ UC Cb := (hmem_comp b.val hbC).choose_spec
        obtain ⟨ra, hra_supp, hra_eq⟩ := hUC_sub Ca a.val ha_in
        obtain ⟨rb, hrb_supp, hrb_eq⟩ := hUC_sub Cb b.val hb_in
        have hCab : Ca = Cb := by
          have hreach : GR.Reachable ra rb :=
            (show GR.Adj ra rb from by change G.Adj ra.val rb.val; rwa [hra_eq, hrb_eq]).reachable
          exact hra_supp.symm.trans ((ConnectedComponent.sound hreach).trans hrb_supp)
        simp only [haB, hbB, ↓reduceDIte]
        have hceq : ∀ (C₁ C₂ : GR.ConnectedComponent) (h : C₁ = C₂)
            (h₁ : b.val ∈ UC C₁) (h₂ : b.val ∈ UC C₂),
            hcol C₂ ⟨b.val, h₂⟩ = hcol C₁ ⟨b.val, h₁⟩ := by
          intro C₁ C₂ h h₁ h₂; subst h; rfl
        have hceq := hceq Ca Cb hCab (hCab ▸ hb_in) hb_in
        rw [hceq]
        exact (hcol Ca).valid (show (G.induce (UC Ca : Set α)).Adj ⟨a.val, ha_in⟩ ⟨b.val, hCab ▸ hb_in⟩ from hab)
  have hdisj_BU : Disjoint B (comps.biUnion UC) := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    obtain ⟨C, _, h⟩ := Finset.mem_biUnion.mp hxC
    obtain ⟨r, _, hr_eq⟩ := hUC_sub C x h
    have hxR : x ∈ R := hr_eq ▸ r.property
    exact (Finset.mem_sdiff.mp hxR).2 (Finset.mem_union_left NB hxB)
  have hpair_disj : Set.PairwiseDisjoint (comps : Set GR.ConnectedComponent) UC := by
    intro C₁ _ C₂ _ hne
    change Disjoint (UC C₁) (UC C₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨r1, hr1, hr1_eq⟩ := hUC_sub C₁ x hx1
    obtain ⟨r2, hr2, hr2_eq⟩ := hUC_sub C₂ x hx2
    have hreq : r1 = r2 := Subtype.ext (hr1_eq.trans hr2_eq.symm)
    exact hne (hr1.symm.trans ((congrArg GR.connectedComponentMk hreq).trans hr2))
  have hD_le : D.card ≤ B'.card + ∑ C ∈ comps, ((DC C).card + 1) := by
    calc
      D.card ≤ B'.card + (comps.biUnion (fun C => insert (yC C) (DC C))).card :=
        Finset.card_union_le _ _
      _ ≤ B'.card + ∑ C ∈ comps, (insert (yC C) (DC C)).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ B'.card + ∑ C ∈ comps, ((DC C).card + 1) :=
        Nat.add_le_add_left (Finset.sum_le_sum fun C _ => Finset.card_insert_le _ _) _
  have hsum_le : ∑ C ∈ comps, ((DC C).card + 1) ≤ ∑ C ∈ comps, (UC C).card :=
    Finset.sum_le_sum fun C _ => hDC_le_UC C
  have hU_card : U.card = B.card + ∑ C ∈ comps, (UC C).card := by
    rw [Finset.card_union_of_disjoint hdisj_BU, Finset.card_biUnion hpair_disj]
  have hU_le_b : U.card ≤ largestInducedBipartiteSubgraphSize G := card_le_largestBip G U hU_bip
  have hγ : connDomNumber G ≤ D.card := connDomNumber_le_card G ⟨hD_conn, hD_dom⟩
  omega

/-- If `G` is connected, bipartite, and `|V| ≥ 3`, then `γ_c(G) + 2 ≤ b(G)`. -/
theorem ge_two_of_isBipartite [Nontrivial α] (G : SimpleGraph α) (hG : G.Connected)
    (h3 : 3 ≤ Fintype.card α) (hbip : G.IsBipartite) :
    connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G := by
  classical
  obtain ⟨T, hT_le, hT_tree⟩ := hG.exists_isTree_le
  obtain ⟨l₁, l₂, hlne, hl₁, hl₂⟩ := tree_exists_two_leaves T hT_tree
  have hl_not_adj : ¬ T.Adj l₁ l₂ := by
    intro hadj
    -- If two leaves of `T` are adjacent, `T` has only 2 vertices, contradicting `|V| ≥ 3`.
    have hnb1 : T.neighborSet l₁ = {l₂} := by
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hl₁
      have hmem : l₂ ∈ T.neighborSet l₁ := hadj
      rw [hz] at hmem; simp only [Set.mem_singleton_iff] at hmem
      rw [hz, hmem]
    have hnb2 : T.neighborSet l₂ = {l₁} := by
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hl₂
      have hmem : l₁ ∈ T.neighborSet l₂ := hadj.symm
      rw [hz] at hmem; simp only [Set.mem_singleton_iff] at hmem
      rw [hz, hmem]
    have hex3 : ∃ u : α, u ≠ l₁ ∧ u ≠ l₂ := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset α) ⊆ {l₁, l₂} := by
        intro u _; by_cases h : u = l₁
        · simp [h]
        · simp [hall u h]
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, Finset.card_pair hlne] at this; omega
    obtain ⟨u, hu1, hu2⟩ := hex3
    obtain ⟨p⟩ := hT_tree.connected l₁ u
    have hstay : ∀ {a b : α} (q : T.Walk a b), a = l₁ ∨ a = l₂ → b = l₁ ∨ b = l₂ := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a₁ b₁ c₁ h1 _ ih =>
        intro ha
        apply ih
        rcases ha with ha1 | ha2
        · right
          rw [ha1] at h1
          have : b₁ ∈ T.neighborSet l₁ := h1
          rw [hnb1] at this; exact this
        · left
          rw [ha2] at h1
          have : b₁ ∈ T.neighborSet l₂ := h1
          rw [hnb2] at this; exact this
    rcases hstay p (Or.inl rfl) with rfl | rfl <;> contradiction
  let B' : Finset α := (Finset.univ.erase l₁).erase l₂
  have hB'_card : B'.card + 2 = Fintype.card α := by
    have h1 : l₂ ∈ Finset.univ.erase l₁ := Finset.mem_erase.mpr ⟨hlne.symm, Finset.mem_univ _⟩
    have hc1 : B'.card + 1 = (Finset.univ.erase l₁).card := Finset.card_erase_add_one h1
    have hc2 := Finset.card_erase_add_one (Finset.mem_univ l₁)
    rw [Finset.card_univ] at hc2
    omega
  have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by omega)
  -- `T` minus `{l₁, l₂}` is connected.
  have hB'_conn : (G.induce (B' : Set α)).Connected := by
    have hT1 := connected_erase_leaf T hT_tree.connected l₁ hl₁
    let T1 : SimpleGraph ({l₁}ᶜ : Set α) := T.induce ({l₁}ᶜ : Set α)
    have hl₂_mem : l₂ ∈ ({l₁}ᶜ : Set α) := by simpa using hlne.symm
    have hl₂_deg1 : (T1.neighborSet ⟨l₂, hl₂_mem⟩).ncard = 1 := by
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hl₂
      have hz_adj : T.Adj l₂ z := by
        have : z ∈ T.neighborSet l₂ := by rw [hz]; simp
        exact this
      have hz_ne1 : z ≠ l₁ := fun h => hl_not_adj (h ▸ hz_adj.symm)
      have hset : T1.neighborSet ⟨l₂, hl₂_mem⟩ = {⟨z, by simpa using hz_ne1⟩} := by
        ext ⟨u, hu⟩
        simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, Subtype.mk.injEq]
        change T.Adj l₂ u ↔ u = z
        have : u ∈ T.neighborSet l₂ ↔ u = z := by rw [hz]; rfl
        exact this
      rw [hset, Set.ncard_singleton]
    have : Nontrivial ({l₁}ᶜ : Set α) := Fintype.one_lt_card_iff_nontrivial.mp (by
      change 1 < Fintype.card {x : α // x ∉ ({l₁} : Set α)}
      rw [Fintype.card_subtype_compl]
      have h1 : Fintype.card {x : α // x ∈ ({l₁} : Set α)} = 1 := by simp
      omega)
    have hT2 := connected_erase_leaf T1 hT1 ⟨l₂, hl₂_mem⟩ hl₂_deg1
    have : Nonempty (B' : Set α) := ⟨⟨hB'_ne.choose, hB'_ne.choose_spec⟩⟩
    refine ⟨fun x y => ?_⟩
    have hx1 : x.val ≠ l₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase x.property)).1
    have hx2 : x.val ≠ l₂ := (Finset.mem_erase.mp x.property).1
    have hy1 : y.val ≠ l₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase y.property)).1
    have hy2 : y.val ≠ l₂ := (Finset.mem_erase.mp y.property).1
    let ax : ({⟨l₂, hl₂_mem⟩}ᶜ : Set ({l₁}ᶜ : Set α)) := ⟨⟨x.val, by simpa using hx1⟩, by
      simp [Subtype.ext_iff, hx2]⟩
    let ay : ({⟨l₂, hl₂_mem⟩}ᶜ : Set ({l₁}ᶜ : Set α)) := ⟨⟨y.val, by simpa using hy1⟩, by
      simp [Subtype.ext_iff, hy2]⟩
    obtain ⟨q⟩ := hT2 ax ay
    have hmap : ∀ {u v : ({⟨l₂, hl₂_mem⟩}ᶜ : Set ({l₁}ᶜ : Set α))}
        (q' : (T1.induce ({⟨l₂, hl₂_mem⟩}ᶜ : Set ({l₁}ᶜ : Set α))).Walk u v),
        (G.induce (B' : Set α)).Reachable
          ⟨u.val.val, Finset.mem_erase.mpr ⟨fun h => u.property (by simpa using Subtype.ext h),
            Finset.mem_erase.mpr ⟨Set.mem_compl_singleton_iff.mp u.val.property, Finset.mem_univ _⟩⟩⟩
          ⟨v.val.val, Finset.mem_erase.mpr ⟨fun h => v.property (by simpa using Subtype.ext h),
            Finset.mem_erase.mpr ⟨Set.mem_compl_singleton_iff.mp v.val.property, Finset.mem_univ _⟩⟩⟩ := by
      intro u v q'
      induction q' with
      | nil => exact Reachable.refl _
      | @cons u₁ v₁ w₁ h1 _ ih =>
        have hstep : (G.induce (B' : Set α)).Adj
            ⟨u₁.val.val, Finset.mem_erase.mpr ⟨fun h => u₁.property (by simpa using Subtype.ext h),
              Finset.mem_erase.mpr ⟨Set.mem_compl_singleton_iff.mp u₁.val.property, Finset.mem_univ _⟩⟩⟩
            ⟨v₁.val.val, Finset.mem_erase.mpr ⟨fun h => v₁.property (by simpa using Subtype.ext h),
              Finset.mem_erase.mpr ⟨Set.mem_compl_singleton_iff.mp v₁.val.property, Finset.mem_univ _⟩⟩⟩ :=
          hT_le h1
        exact hstep.reachable.trans ih
    exact hmap q
  have hB'_dom : ∀ u ∈ (Finset.univ : Finset α), u ∈ B' ∨ ∃ v ∈ B', G.Adj v u := by
    intro u _
    by_cases hu1 : u = l₁
    · rw [hu1]; right
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hl₁
      have hadj : T.Adj l₁ z := by
        have : z ∈ T.neighborSet l₁ := by rw [hz]; simp
        exact this
      refine ⟨z, Finset.mem_erase.mpr ⟨fun h => hl_not_adj (h ▸ hadj),
        Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ _⟩⟩, (hT_le hadj).symm⟩
    · by_cases hu2 : u = l₂
      · rw [hu2]; right
        obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hl₂
        have hadj : T.Adj l₂ z := by
          have : z ∈ T.neighborSet l₂ := by rw [hz]; simp
          exact this
        refine ⟨z, Finset.mem_erase.mpr ⟨hadj.ne.symm,
          Finset.mem_erase.mpr ⟨fun h => hl_not_adj (h ▸ hadj.symm), Finset.mem_univ _⟩⟩, (hT_le hadj).symm⟩
      · left; exact Finset.mem_erase.mpr ⟨hu2, Finset.mem_erase.mpr ⟨hu1, Finset.mem_univ _⟩⟩
  have hbip_univ : (G.induce ((Finset.univ : Finset α) : Set α)).IsBipartite := by
    obtain ⟨c⟩ := hbip
    exact ⟨Coloring.mk (fun x => c x.val) fun hab => c.valid hab⟩
  exact two_removal G hG Finset.univ B' (Finset.subset_univ _) (by rw [Finset.card_univ]; omega)
    hbip_univ hB'_conn hB'_ne hB'_dom (fun y hy _ => (hy (Finset.mem_univ y)).elim)

/-- Helper: in any finite connected graph `H` with root `v`, there exists a spanning tree `T ≤ H`
such that every neighbor of `v` in `H` is also a neighbor of `v` in `T` (a BFS spanning tree). -/
private lemma exists_bfs_tree {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hH : H.Connected) (v : V) :
    ∃ T : SimpleGraph V, T ≤ H ∧ T.IsTree ∧ ∀ u : V, H.Adj v u → T.Adj v u := by
  classical
  -- For every `u ≠ v`, pick a parent `p u` adjacent to `u` with `H.dist v (p u) + 1 = H.dist v u`.
  have hparent : ∀ u : V, u ≠ v → ∃ w : V, H.Adj u w ∧ H.dist v w + 1 = H.dist v u := by
    intro u huv
    obtain ⟨q, hq⟩ := (hH v u).exists_walk_length_eq_dist
    have hq_pos : 1 ≤ q.length := by
      have : H.dist v u ≠ 0 := fun h => huv ((SimpleGraph.Connected.dist_eq_zero_iff hH).mp h).symm
      omega
    -- Take the penultimate vertex of `q`, or reverse `q` and take the first step!
    let qr := q.reverse
    cases hqr : qr with
    | nil => exact (huv rfl).elim
    | @cons a b c h1 q' =>
      -- `a = u`, `c = v`, `h1 : H.Adj u b`, `q' : H.Walk b v`
      have hlen_q' : q'.length + 1 = H.dist v u := by
        have := congrArg Walk.length hqr
        simp [qr, hq] at this; omega
      have hdb_le : H.dist v b ≤ q'.length := by
        rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le q'
      have htri := SimpleGraph.Connected.dist_triangle hH (u := v) (v := b) (w := u)
      have h1d : H.dist b u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h1.symm
      exact ⟨b, h1, by omega⟩
  let parent : V → V := fun u =>
    if h : u = v then v else (hparent u h).choose
  have hparent_adj : ∀ u, u ≠ v → H.Adj u (parent u) := fun u h => by
    simp only [parent, h, ↓reduceDIte]; exact (hparent u h).choose_spec.1
  have hparent_dist : ∀ u, u ≠ v → H.dist v (parent u) + 1 = H.dist v u := fun u h => by
    simp only [parent, h, ↓reduceDIte]; exact (hparent u h).choose_spec.2
  -- Define `T.Adj x y := (x ≠ v ∧ parent x = y) ∨ (y ≠ v ∧ parent y = x)`.
  let T : SimpleGraph V := {
    Adj := fun x y => (x ≠ v ∧ parent x = y) ∨ (y ≠ v ∧ parent y = x)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun x h => by
      rcases h with ⟨hx, hp⟩ | ⟨hx, hp⟩
      · exact (hparent_adj x hx).ne hp.symm
      · exact (hparent_adj x hx).ne hp.symm⟩
  }
  have hT_le : T ≤ H := by
    intro x y h
    rcases h with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · exact hparent_adj x hx
    · exact (hparent_adj y hy).symm
  have hT_conn : T.Connected := by
    have : Nonempty V := ⟨v⟩
    have hto_v : ∀ d : ℕ, ∀ u : V, H.dist v u = d → T.Reachable u v := by
      intro d
      induction d with
      | zero =>
        intro u hu
        have := (SimpleGraph.Connected.dist_eq_zero_iff hH).mp hu
        subst this; exact Reachable.refl _
      | succ m ih =>
        intro u hu
        have huv : u ≠ v := fun h => by subst h; simp at hu
        have hstep : T.Adj u (parent u) := Or.inl ⟨huv, rfl⟩
        have hdm : H.dist v (parent u) = m := by have := hparent_dist u huv; omega
        exact hstep.reachable.trans (ih (parent u) hdm)
    exact ⟨fun a b => (hto_v (H.dist v a) a rfl).trans (hto_v (H.dist v b) b rfl).symm⟩
  -- `T` is acyclic: in any cycle `c`, the vertex `z` of maximum `H.dist v z` has two distinct
  -- neighbors on `c` with strictly smaller `H.dist v ·`, impossible since `z` has only one parent!
  have hT_acyc : T.IsAcyclic := by
    intro u c hc
    -- Let `z` be a vertex in `c.support` maximizing `H.dist v z`.
    have hsupp_ne : c.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨z, hz_mem, hz_max⟩ := c.support.toFinset.exists_max_image (fun x => H.dist v x) hsupp_ne
    -- Every neighbor `y` of `z` in `T` has `H.dist v y ≠ H.dist v z`.
    -- In fact, any neighbor `y` of `z` in `c` must have `H.dist v y ≤ H.dist v z`, hence `H.dist v y < H.dist v z`,
    -- which forces `y = parent z`! So `z` can only have 1 distinct neighbor in `c`, contradicting `hc`!
    have hT_nb_lt : ∀ y : V, T.Adj z y → H.dist v y ≤ H.dist v z → z ≠ v ∧ y = parent z := by
      intro y hzy hle
      rcases hzy with ⟨hzv, rfl⟩ | ⟨hyv, hpy⟩
      · exact ⟨hzv, rfl⟩
      · have := hparent_dist y hyv; rw [hpy] at this; omega
    -- Rotate `c` to start at `z`.
    have hz_supp : z ∈ c.support := List.mem_toFinset.mp hz_mem
    let cr := c.rotate z hz_supp
    have hcr_cyc : cr.IsCycle := hc.rotate hz_supp
    have hcr_supp : ∀ x ∈ cr.support, x ∈ c.support := by
      intro x hx
      obtain ⟨n, hn⟩ := c.support_rotate z hz_supp
      cases hcr_eq : cr with
      | nil => simp [hcr_eq] at hx; subst hx; exact hz_supp
      | @cons a b d h1 q' =>
        rw [hcr_eq, Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx_tail
        · exact hz_supp
        · have hx_t : x ∈ cr.support.tail := by rw [hcr_eq, Walk.support_cons]; exact hx_tail
          have hx_rot : x ∈ cr.support.tail.rotate n := List.mem_rotate.mpr hx_t
          rw [hn] at hx_rot
          exact List.mem_of_mem_tail hx_rot
    -- `cr` is a cycle at `z`, so `cr.length ≥ 3`, and `cr.getVert 1` and `cr.getVert (cr.length - 1)`
    -- are two DISTINCT neighbors of `z` in `cr.support`!
    have hlen3 : 3 ≤ cr.length := hcr_cyc.three_le_length
    let y1 := cr.getVert 1
    let y2 := cr.getVert (cr.length - 1)
    have hy1_adj : T.Adj z y1 := by
      have := cr.adj_getVert_succ (i := 0) (by omega)
      simpa [y1] using this
    have hy2_adj : T.Adj z y2 := by
      have := cr.adj_getVert_succ (i := cr.length - 1) (by omega)
      rw [show cr.length - 1 + 1 = cr.length by omega, Walk.getVert_length] at this
      exact this.symm
    have hy1_mem : y1 ∈ c.support := hcr_supp y1 (cr.getVert_mem_support 1)
    have hy2_mem : y2 ∈ c.support := hcr_supp y2 (cr.getVert_mem_support (cr.length - 1))
    have hy1_eq : y1 = parent z := (hT_nb_lt y1 hy1_adj (hz_max y1 (List.mem_toFinset.mpr hy1_mem))).2
    have hy2_eq : y2 = parent z := (hT_nb_lt y2 hy2_adj (hz_max y2 (List.mem_toFinset.mpr hy2_mem))).2
    -- But `cr.support.tail` is Nodup (since `cr.IsCycle`), and `y1` is at index `0` of `cr.support.tail`,
    -- while `y2` is at index `cr.length - 2` of `cr.support.tail` (and `0 < cr.length - 2`), so `y1 ≠ y2`!
    have hnodup : cr.support.tail.Nodup := hcr_cyc.support_nodup
    have hget_tail : ∀ (w : T.Walk z z) (i : ℕ) (hi : i < w.length),
        w.support.tail[i]'(by simp [w.length_support]; omega) = w.getVert (i + 1) := by
      intro w i hi
      cases w with
      | nil => simp at hi
      | @cons a b d h1 q' =>
        simp only [Walk.support_cons, List.tail_cons, Walk.getVert_cons_succ]
        have haux : ∀ {a' b' : V} (q : T.Walk a' b') (k : ℕ) (hk : k < q.support.length),
            q.support[k] = q.getVert k := by
          intro a' b' q
          induction q with
          | nil =>
            intro k hk; simp only [Walk.support_nil, List.length_singleton] at hk
            have hk0 : k = 0 := by omega
            subst hk0; rfl
          | @cons x₁ y₁ z₁ _ q'' ih =>
            intro k hk; cases k with
            | zero => rfl
            | succ m => exact ih m (by simpa using hk)
        exact haux q' i (by simp [q'.length_support]; simp at hi; omega)
    have hne_idx : (0 : ℕ) ≠ cr.length - 2 := by omega
    have h1_lt : 0 < cr.support.tail.length := by simp [cr.length_support]; omega
    have h2_lt : cr.length - 2 < cr.support.tail.length := by simp [cr.length_support]; omega
    have hne_val : cr.support.tail[0]'h1_lt ≠ cr.support.tail[cr.length - 2]'h2_lt := by
      intro heq
      exact hne_idx ((List.Nodup.getElem_inj_iff hnodup).mp heq)
    rw [hget_tail cr 0 (by omega), hget_tail cr (cr.length - 2) (by omega),
      show cr.length - 2 + 1 = cr.length - 1 by omega] at hne_val
    exact hne_val (hy1_eq.trans hy2_eq.symm)
  have hT_nb_v : ∀ u : V, H.Adj v u → T.Adj v u := by
    intro u hvu
    have huv : u ≠ v := hvu.ne.symm
    have hdu : H.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hvu
    have hdp : H.dist v (parent u) = 0 := by have := hparent_dist u huv; omega
    have hpv : parent u = v := ((SimpleGraph.Connected.dist_eq_zero_iff hH).mp hdp).symm
    exact Or.inr ⟨huv, hpv⟩
  exact ⟨T, hT_le, ⟨hT_conn, hT_acyc⟩, hT_nb_v⟩

/-- Helper: any finite tree `T` with a vertex `v` of degree `≥ 3` has at least 3 leaves. -/
private lemma tree_three_leaves_of_deg_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) (v : V) (hv3 : 3 ≤ T.degree v) :
    3 ≤ (Finset.univ.filter fun u : V => T.degree u = 1).card := by
  -- Handshaking lemma: `∑ u, T.degree u = 2 * |E(T)| = 2 * (|V| - 1)`.
  have hcard_ge : 2 ≤ Fintype.card V := by
    have := T.degree_lt_card_verts v; omega
  have hhand : ∑ u : V, T.degree u = 2 * (Fintype.card V - 1) := by
    have h1 := T.sum_degrees_eq_twice_card_edges
    have h2 : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    omega
  -- Every vertex in a connected graph on ≥ 2 vertices has degree ≥ 1.
  have hdeg_pos : ∀ u : V, 1 ≤ T.degree u := by
    intro u
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hwu⟩ := exists_ne u
    obtain ⟨p⟩ := hT.connected u w
    cases p with
    | nil => exact (hwu rfl).elim
    | @cons _ b _ h1 _ =>
      exact Finset.card_pos.mpr ⟨b, by simp [h1]⟩
  let L : Finset V := Finset.univ.filter fun u => T.degree u = 1
  let M : Finset V := Finset.univ.filter fun u => 2 ≤ T.degree u
  have hdisj : Disjoint L M := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hunion : L ∪ M = Finset.univ := by
    ext u; simp only [L, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hdeg_pos u; omega
  have hvM : v ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
  have hsum_L : ∑ u ∈ L, T.degree u = L.card := by
    calc
      ∑ u ∈ L, T.degree u = ∑ u ∈ L, 1 := Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
      _ = L.card := by simp
  have hsum_M : 2 * M.card + 1 ≤ ∑ u ∈ M, T.degree u := by
    have hsplit := Finset.add_sum_erase M (fun u => T.degree u) hvM
    have hrest : ∑ u ∈ M.erase v, 2 ≤ ∑ u ∈ M.erase v, T.degree u :=
      Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
    have hrest_val : ∑ u ∈ M.erase v, 2 = 2 * (M.card - 1) := by
      simp [Finset.card_erase_of_mem hvM, mul_comm]
    have hM_pos : 1 ≤ M.card := Finset.card_pos.mpr ⟨v, hvM⟩
    omega
  have hcard_sum : L.card + M.card = Fintype.card V := by
    have := congrArg Finset.card hunion
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_univ] at this
  have hdeg_split : ∑ u : V, T.degree u = (∑ u ∈ L, T.degree u) + (∑ u ∈ M, T.degree u) := by
    rw [← Finset.sum_union hdisj, hunion]
  show 3 ≤ L.card
  omega

/-- Lemma 4.2 (`claw_lemma`):
If `G` is connected and contains an induced claw `K_{1,3}`, then `γ_c(G) + 2 ≤ b(G)`. -/
theorem claw_lemma [Nontrivial α] (G : SimpleGraph α) (hG : G.Connected)
    (v a b c : α)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : ¬ G.Adj a b) (hac : ¬ G.Adj a c) (hbc : ¬ G.Adj b c)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (hbc_ne : b ≠ c) :
    connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G := by
  classical
  let K : Finset α := {v, a, b, c}
  have hK_conn : (G.induce (K : Set α)).Connected := by
    have : Nonempty (K : Set α) := ⟨⟨v, by simp [K]⟩⟩
    have hto_v : ∀ x : (K : Set α), (G.induce (K : Set α)).Reachable x ⟨v, by simp [K]⟩ := by
      intro x
      have hx : x.val = v ∨ x.val = a ∨ x.val = b ∨ x.val = c := by simpa [K] using x.property
      rcases hx with hx | hx | hx | hx
      · exact (show x = ⟨v, by simp [K]⟩ from Subtype.ext hx) ▸ Reachable.refl _
      · exact (show (G.induce (K : Set α)).Adj x ⟨v, by simp [K]⟩ from by
          change G.Adj x.val v; rw [hx]; exact hva.symm).reachable
      · exact (show (G.induce (K : Set α)).Adj x ⟨v, by simp [K]⟩ from by
          change G.Adj x.val v; rw [hx]; exact hvb.symm).reachable
      · exact (show (G.induce (K : Set α)).Adj x ⟨v, by simp [K]⟩ from by
          change G.Adj x.val v; rw [hx]; exact hvc.symm).reachable
    exact ⟨fun x y => (hto_v x).trans (hto_v y).symm⟩
  have hK_bip : (G.induce (K : Set α)).IsBipartite := by
    refine ⟨Coloring.mk (fun x => if x.val = v then (0 : Fin 2) else 1) ?_⟩
    intro x y hxy
    have hx : x.val = v ∨ x.val = a ∨ x.val = b ∨ x.val = c := by simpa [K] using x.property
    have hy : y.val = v ∨ y.val = a ∨ y.val = b ∨ y.val = c := by simpa [K] using y.property
    rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy
    · exact (hxy.ne (Subtype.ext (hx.trans hy.symm))).elim
    · simp [hx, hy, hva.ne.symm]
    · simp [hx, hy, hvb.ne.symm]
    · simp [hx, hy, hvc.ne.symm]
    · simp [hx, hy, hva.ne.symm]
    · exact (hxy.ne (Subtype.ext (hx.trans hy.symm))).elim
    · exact (hab (by change G.Adj x.val y.val at hxy; rwa [hx, hy] at hxy)).elim
    · exact (hac (by change G.Adj x.val y.val at hxy; rwa [hx, hy] at hxy)).elim
    · simp [hx, hy, hvb.ne.symm]
    · exact (hab (by change G.Adj x.val y.val at hxy; rw [hx, hy] at hxy; exact hxy.symm)).elim
    · exact (hxy.ne (Subtype.ext (hx.trans hy.symm))).elim
    · exact (hbc (by change G.Adj x.val y.val at hxy; rwa [hx, hy] at hxy)).elim
    · simp [hx, hy, hvc.ne.symm]
    · exact (hac (by change G.Adj x.val y.val at hxy; rw [hx, hy] at hxy; exact hxy.symm)).elim
    · exact (hbc (by change G.Adj x.val y.val at hxy; rw [hx, hy] at hxy; exact hxy.symm)).elim
    · exact (hxy.ne (Subtype.ext (hx.trans hy.symm))).elim
  -- Extend `K` to a maximal connected induced bipartite set `B ⊇ K`.
  let good : Finset (Finset α) := Finset.univ.filter fun s =>
    K ⊆ s ∧ (G.induce (s : Set α)).Connected ∧ (G.induce (s : Set α)).IsBipartite
  have hgood_ne : good.Nonempty :=
    ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hK_conn, hK_bip⟩⟩
  obtain ⟨B, hB_mem, hB_max⟩ := good.exists_max_image Finset.card hgood_ne
  have hB_props := (Finset.mem_filter.mp hB_mem).2
  have hKB : K ⊆ B := hB_props.1
  have hB_conn : (G.induce (B : Set α)).Connected := hB_props.2.1
  have hB_bip : (G.induce (B : Set α)).IsBipartite := hB_props.2.2
  obtain ⟨cB⟩ := hB_bip
  have hvB : v ∈ B := hKB (by simp [K])
  have haB : a ∈ B := hKB (by simp [K])
  have hbB : b ∈ B := hKB (by simp [K])
  have hcB : c ∈ B := hKB (by simp [K])
  -- Every `y ∉ B` with a neighbor in `B` sees BOTH colors of `cB` in `B`.
  have hNB_both : ∀ y : α, y ∉ B → (∃ u ∈ B, G.Adj u y) →
      ∀ col : Fin 2, ∃ u : B, cB u = col ∧ G.Adj u.val y := by
    intro y hyB ⟨u0, hu0B, hu0y⟩ col
    by_contra hnone; push Not at hnone
    have hconn' : (G.induce ((insert y B : Finset α) : Set α)).Connected := by
      have : Nonempty ((insert y B : Finset α) : Set α) := ⟨⟨v, by simp [hvB]⟩⟩
      have hlift : ∀ (x z : B),
          (G.induce ((insert y B : Finset α) : Set α)).Reachable
            ⟨x.val, by simp⟩ ⟨z.val, by simp⟩ := by
        intro x z
        obtain ⟨p⟩ := hB_conn x z
        induction p with
        | nil => exact Reachable.refl _
        | @cons a₁ b₁ c₁ h1 _ ih =>
          exact (show (G.induce ((insert y B : Finset α) : Set α)).Adj
            ⟨a₁.val, by simp⟩ ⟨b₁.val, by simp⟩ from h1).reachable.trans ih
      have htoB : ∀ x : ((insert y B : Finset α) : Set α),
          ∃ z : B, (G.induce ((insert y B : Finset α) : Set α)).Reachable x ⟨z.val, by simp⟩ := by
        intro x
        have hx : x.val = y ∨ x.val ∈ B := by simpa using x.property
        rcases hx with hx | hx
        · exact ⟨⟨u0, hu0B⟩, (show (G.induce ((insert y B : Finset α) : Set α)).Adj x ⟨u0, by simp [hu0B]⟩
            from by change G.Adj x.val u0; rw [hx]; exact hu0y.symm).reachable⟩
        · exact ⟨⟨x.val, hx⟩, Reachable.refl _⟩
      exact ⟨fun x z => by
        obtain ⟨bx, hbx⟩ := htoB x; obtain ⟨bz, hbz⟩ := htoB z
        exact hbx.trans ((hlift bx bz).trans hbz.symm)⟩
    have hbip' : (G.induce ((insert y B : Finset α) : Set α)).IsBipartite := by
      refine ⟨Coloring.mk (fun x => if hx : x.val ∈ B then cB ⟨x.val, hx⟩ else col) ?_⟩
      intro x z hxz
      by_cases hx : x.val ∈ B
      · by_cases hz : z.val ∈ B
        · simp only [hx, hz, ↓reduceDIte]
          exact cB.valid (show (G.induce (B : Set α)).Adj ⟨x.val, hx⟩ ⟨z.val, hz⟩ from hxz)
        · have hzy : z.val = y := by simpa [hz] using z.property
          simp only [hx, hz, ↓reduceDIte]
          intro heq
          exact hnone ⟨x.val, hx⟩ heq (by change G.Adj x.val z.val at hxz; rwa [hzy] at hxz)
      · by_cases hz : z.val ∈ B
        · have hxy : x.val = y := by simpa [hx] using x.property
          simp only [hx, hz, ↓reduceDIte]
          intro heq
          exact hnone ⟨z.val, hz⟩ heq.symm (by change G.Adj x.val z.val at hxz; rw [hxy] at hxz; exact hxz.symm)
        · have hxy : x.val = y := by simpa [hx] using x.property
          have hzy : z.val = y := by simpa [hz] using z.property
          exact (hxz.ne (Subtype.ext (hxy.trans hzy.symm))).elim
    have hins : insert y B ∈ good := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hKB.trans (Finset.subset_insert y B), hconn', hbip'⟩
    have hle := hB_max (insert y B) hins
    rw [Finset.card_insert_of_notMem hyB] at hle
    omega
  -- Take a BFS spanning tree `TB` of `G[B]` rooted at `⟨v, hvB⟩`.
  obtain ⟨TB, hTB_le, hTB_tree, hTB_v⟩ := exists_bfs_tree (G.induce (B : Set α)) hB_conn ⟨v, hvB⟩
  have hdeg_v : 3 ≤ TB.degree ⟨v, hvB⟩ := by
    have hsub : ({⟨a, haB⟩, ⟨b, hbB⟩, ⟨c, hcB⟩} : Finset (B : Set α)) ⊆ TB.neighborFinset ⟨v, hvB⟩ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl | rfl
      · exact hTB_v ⟨a, haB⟩ hva
      · exact hTB_v ⟨b, hbB⟩ hvb
      · exact hTB_v ⟨c, hcB⟩ hvc
    have hc3 : ({⟨a, haB⟩, ⟨b, hbB⟩, ⟨c, hcB⟩} : Finset (B : Set α)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hab_ne, hac_ne]),
          Finset.card_insert_of_notMem (by simp [Subtype.ext_iff, hbc_ne]), Finset.card_singleton]
    have := Finset.card_le_card hsub
    rw [hc3, SimpleGraph.card_neighborFinset_eq_degree] at this
    exact this
  -- `TB` has ≥ 3 leaves, so by Pigeonhole on `Fin 2`, two distinct leaves `l₁, l₂` have the same color!
  let leaves : Finset (B : Set α) := Finset.univ.filter fun u => TB.degree u = 1
  have hleaves_ge3 : 3 ≤ leaves.card := tree_three_leaves_of_deg_ge_three TB hTB_tree ⟨v, hvB⟩ hdeg_v
  have hex_same : ∃ l₁ ∈ leaves, ∃ l₂ ∈ leaves, l₁ ≠ l₂ ∧ cB l₁ = cB l₂ := by
    by_contra hno; push Not at hno
    have hinj : Set.InjOn cB (leaves : Set (B : Set α)) := by
      intro x hx y hy hxy
      by_contra hne
      exact hno x hx y hy hne hxy
    have hle := Finset.card_le_card_of_injOn cB (fun _ _ => Finset.mem_univ _) hinj
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨l₁, hl₁_mem, l₂, hl₂_mem, hlne, hl_col⟩ := hex_same
  have hl₁_deg : (TB.neighborSet l₁).ncard = 1 := by
    have := (Finset.mem_filter.mp hl₁_mem).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at this
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset] at this
    exact this
  have hl₂_deg : (TB.neighborSet l₂).ncard = 1 := by
    have := (Finset.mem_filter.mp hl₂_mem).2
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at this
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset] at this
    exact this
  have hl_not_adj : ¬ TB.Adj l₁ l₂ := fun hadj => cB.valid (hTB_le hadj) hl_col
  have hB_ge4 : 4 ≤ B.card := by
    have hK4 : K.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hva.ne, hvb.ne, hvc.ne]),
          Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]),
          Finset.card_insert_of_notMem (by simp [hbc_ne]), Finset.card_singleton]
    have := Finset.card_le_card hKB; omega
  let B' : Finset α := (B.erase l₁.val).erase l₂.val
  have hB'_sub : B' ⊆ B := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hlne_val : l₁.val ≠ l₂.val := fun h => hlne (Subtype.ext h)
  have hB'_card : B'.card + 2 = B.card := by
    have h1 : l₂.val ∈ B.erase l₁.val := Finset.mem_erase.mpr ⟨hlne_val.symm, l₂.property⟩
    have hc1 : B'.card + 1 = (B.erase l₁.val).card := Finset.card_erase_add_one h1
    have hc2 := Finset.card_erase_add_one l₁.property
    omega
  have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by omega)
  have hB'_conn : (G.induce (B' : Set α)).Connected := by
    have hcardB : Fintype.card (B : Set α) = B.card := by simp
    have : Nontrivial (B : Set α) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hT1 := connected_erase_leaf TB hTB_tree.connected l₁ hl₁_deg
    let T1 : SimpleGraph ({l₁}ᶜ : Set (B : Set α)) := TB.induce ({l₁}ᶜ : Set (B : Set α))
    have hl₂_mem1 : l₂ ∈ ({l₁}ᶜ : Set (B : Set α)) := by simpa using hlne.symm
    have hl₂_deg1 : (T1.neighborSet ⟨l₂, hl₂_mem1⟩).ncard = 1 := by
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hl₂_deg
      have hz_adj : TB.Adj l₂ z := by
        have : z ∈ TB.neighborSet l₂ := by rw [hz]; simp
        exact this
      have hz_ne1 : z ≠ l₁ := fun h => hl_not_adj (h ▸ hz_adj.symm)
      have hset : T1.neighborSet ⟨l₂, hl₂_mem1⟩ = {⟨z, by simpa using hz_ne1⟩} := by
        ext ⟨u, hu⟩
        simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, Subtype.mk.injEq]
        change TB.Adj l₂ u ↔ u = z
        have : u ∈ TB.neighborSet l₂ ↔ u = z := by rw [hz]; rfl
        exact this
      rw [hset, Set.ncard_singleton]
    have : Nontrivial ({l₁}ᶜ : Set (B : Set α)) := Fintype.one_lt_card_iff_nontrivial.mp (by
      change 1 < Fintype.card {x : (B : Set α) // x ∉ ({l₁} : Set (B : Set α))}
      rw [Fintype.card_subtype_compl]
      have h1 : Fintype.card {x : (B : Set α) // x ∈ ({l₁} : Set (B : Set α))} = 1 := by simp
      omega)
    have hT2 := connected_erase_leaf T1 hT1 ⟨l₂, hl₂_mem1⟩ hl₂_deg1
    have : Nonempty (B' : Set α) := ⟨⟨hB'_ne.choose, hB'_ne.choose_spec⟩⟩
    refine ⟨fun x y => ?_⟩
    have hxB : x.val ∈ B := hB'_sub x.property
    have hyB : y.val ∈ B := hB'_sub y.property
    have hx1 : (⟨x.val, hxB⟩ : B) ≠ l₁ := fun h =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase x.property)).1 (congrArg Subtype.val h)
    have hx2 : (⟨x.val, hxB⟩ : B) ≠ l₂ := fun h =>
      (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val h)
    have hy1 : (⟨y.val, hyB⟩ : B) ≠ l₁ := fun h =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase y.property)).1 (congrArg Subtype.val h)
    have hy2 : (⟨y.val, hyB⟩ : B) ≠ l₂ := fun h =>
      (Finset.mem_erase.mp y.property).1 (congrArg Subtype.val h)
    let ax : ({⟨l₂, hl₂_mem1⟩}ᶜ : Set ({l₁}ᶜ : Set (B : Set α))) :=
      ⟨⟨⟨x.val, hxB⟩, by simpa using hx1⟩, by simp [Subtype.ext_iff, hx2]⟩
    let ay : ({⟨l₂, hl₂_mem1⟩}ᶜ : Set ({l₁}ᶜ : Set (B : Set α))) :=
      ⟨⟨⟨y.val, hyB⟩, by simpa using hy1⟩, by simp [Subtype.ext_iff, hy2]⟩
    obtain ⟨q⟩ := hT2 ax ay
    have hmap : ∀ {u v : ({⟨l₂, hl₂_mem1⟩}ᶜ : Set ({l₁}ᶜ : Set (B : Set α)))}
        (q' : (T1.induce ({⟨l₂, hl₂_mem1⟩}ᶜ : Set ({l₁}ᶜ : Set (B : Set α)))).Walk u v),
        (G.induce (B' : Set α)).Reachable
          ⟨u.val.val.val, Finset.mem_erase.mpr ⟨fun h => u.property (by simpa using Subtype.ext (Subtype.ext h)),
            Finset.mem_erase.mpr ⟨fun h => u.val.property (by simpa using Subtype.ext h), u.val.val.property⟩⟩⟩
          ⟨v.val.val.val, Finset.mem_erase.mpr ⟨fun h => v.property (by simpa using Subtype.ext (Subtype.ext h)),
            Finset.mem_erase.mpr ⟨fun h => v.val.property (by simpa using Subtype.ext h), v.val.val.property⟩⟩⟩ := by
      intro u v q'
      induction q' with
      | nil => exact Reachable.refl _
      | @cons u₁ v₁ w₁ h1 _ ih =>
        have hstep : (G.induce (B' : Set α)).Adj
            ⟨u₁.val.val.val, Finset.mem_erase.mpr ⟨fun h => u₁.property (by simpa using Subtype.ext (Subtype.ext h)),
              Finset.mem_erase.mpr ⟨fun h => u₁.val.property (by simpa using Subtype.ext h), u₁.val.val.property⟩⟩⟩
            ⟨v₁.val.val.val, Finset.mem_erase.mpr ⟨fun h => v₁.property (by simpa using Subtype.ext (Subtype.ext h)),
              Finset.mem_erase.mpr ⟨fun h => v₁.val.property (by simpa using Subtype.ext h), v₁.val.val.property⟩⟩⟩ :=
          hTB_le h1
        exact hstep.reachable.trans ih
    exact hmap q
  have hB'_dom_B : ∀ u ∈ B, u ∈ B' ∨ ∃ w ∈ B', G.Adj w u := by
    intro u huB
    by_cases hu1 : u = l₁.val
    · rw [hu1]; right
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hl₁_deg
      have hadj : TB.Adj l₁ z := by
        have : z ∈ TB.neighborSet l₁ := by rw [hz]; simp
        exact this
      refine ⟨z.val, Finset.mem_erase.mpr ⟨fun h => hl_not_adj (Subtype.ext h ▸ hadj),
        Finset.mem_erase.mpr ⟨fun h => hadj.ne (Subtype.ext h.symm), z.property⟩⟩, (hTB_le hadj).symm⟩
    · by_cases hu2 : u = l₂.val
      · rw [hu2]; right
        obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hl₂_deg
        have hadj : TB.Adj l₂ z := by
          have : z ∈ TB.neighborSet l₂ := by rw [hz]; simp
          exact this
        refine ⟨z.val, Finset.mem_erase.mpr ⟨fun h => hadj.ne (Subtype.ext h.symm),
          Finset.mem_erase.mpr ⟨fun h => hl_not_adj (Subtype.ext h ▸ hadj.symm), z.property⟩⟩, (hTB_le hadj).symm⟩
      · left; exact Finset.mem_erase.mpr ⟨hu2, Finset.mem_erase.mpr ⟨hu1, huB⟩⟩
  have hB'_dom_NB : ∀ y : α, y ∉ B → (∃ u ∈ B, G.Adj u y) → ∃ w ∈ B', G.Adj w y := by
    intro y hyB hex
    let opp : Fin 2 := cB l₁ + 1
    have hopp_ne : opp ≠ cB l₁ := by
      dsimp [opp]; generalize cB l₁ = x; fin_cases x <;> decide
    obtain ⟨u, hu_col, huy⟩ := hNB_both y hyB hex opp
    have hu_ne1 : u.val ≠ l₁.val := fun h => hopp_ne (by rw [← hu_col]; congr 1; exact Subtype.ext h)
    have hu_ne2 : u.val ≠ l₂.val := fun h => hopp_ne (by rw [← hu_col, hl_col]; congr 1; exact Subtype.ext h)
    exact ⟨u.val, Finset.mem_erase.mpr ⟨hu_ne2, Finset.mem_erase.mpr ⟨hu_ne1, u.property⟩⟩, huy⟩
  exact two_removal G hG B B' hB'_sub (by omega) ⟨cB⟩ hB'_conn hB'_ne hB'_dom_B hB'_dom_NB

end TwoRemovalAndClaw

section InducedOddCycleReduction

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `G` is claw-free: it contains no induced `K_{1,3}`. -/
def IsClawFree (G : SimpleGraph α) : Prop :=
  ∀ v a b c : α, G.Adj v a → G.Adj v b → G.Adj v c →
    a ≠ b → a ≠ c → b ≠ c → G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- `c : Fin L → α` is an induced odd cycle of length `L ≥ 5` in `G`. -/
def HasInducedOddCycle (G : SimpleGraph α) (L : ℕ) (c : Fin L → α) : Prop :=
  5 ≤ L ∧ L % 2 = 1 ∧ Function.Injective c ∧
    ∀ i j : Fin L, G.Adj (c i) (c j) ↔ (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val

/-- Helper: if `G` is connected and `G.radius.toNat = 3`, then `G` has a connected induced
bipartite subgraph of cardinality `4` (an induced `P_4`). -/
private lemma exists_conn_bip_card_ge_four [Nontrivial α] (G : SimpleGraph α)
    (hG : G.Connected) (hr3 : G.radius.toNat = 3) :
    ∃ S : Finset α, 4 ≤ S.card ∧ (G.induce (S : Set α)).Connected ∧
      (G.induce (S : Set α)).IsBipartite := by
  classical
  obtain ⟨x⟩ := (inferInstance : Nonempty α)
  -- `3 ≤ G.eccent x` since `G.radius ≤ G.eccent x`.
  have hrad_eq : G.radius = (3 : ENat) := by
    have htop : G.radius ≠ ⊤ := by
      intro h; rw [h] at hr3; simp at hr3
    have := ENat.natCast_toNat htop
    rw [hr3] at this; exact this.symm
  have hecc_ge : (3 : ENat) ≤ G.eccent x := by
    rw [← hrad_eq]; exact iInf_le G.eccent x
  -- Since `G` is finite and connected, `G.eccent x = ⨆ y, G.edist x y` is attained by some `y`.
  have hex_y : ∃ y : α, 3 ≤ G.dist x y := by
    by_contra hno; push Not at hno
    have hle2 : G.eccent x ≤ (2 : ENat) := by
      unfold SimpleGraph.eccent
      refine iSup_le fun y => ?_
      have hy : G.dist x y ≤ 2 := by have := hno y; omega
      obtain ⟨q, hq⟩ := (hG x y).exists_walk_length_eq_dist
      calc G.edist x y ≤ (q.length : ENat) := G.edist_le q
        _ = (G.dist x y : ENat) := by exact_mod_cast hq
        _ ≤ (2 : ENat) := by exact_mod_cast hy
    have : (3 : ENat) ≤ 2 := hecc_ge.trans hle2
    exact absurd this (by decide)
  obtain ⟨y, hy3⟩ := hex_y
  obtain ⟨p, hp_len⟩ := (hG x y).exists_walk_length_eq_dist
  -- For every `k ≤ p.length`, `G.dist x (p.getVert k) = k`.
  have hdist_le : ∀ (k : ℕ), k ≤ p.length → G.dist x (p.getVert k) ≤ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 : G.Adj (p.getVert m) (p.getVert (m + 1)) := p.adj_getVert_succ (by omega)
      have htri := SimpleGraph.Connected.dist_triangle hG (u := x) (v := p.getVert m) (w := p.getVert (m + 1))
      have hd1 : G.dist (p.getVert m) (p.getVert (m + 1)) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr h1
      have := ih (by omega)
      omega
  have hdist_rem : ∀ (t : ℕ), t ≤ p.length → G.dist (p.getVert (p.length - t)) y ≤ t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 : G.Adj (p.getVert (p.length - (m + 1))) (p.getVert (p.length - m)) := by
        have := p.adj_getVert_succ (i := p.length - (m + 1)) (by omega)
        rwa [show p.length - (m + 1) + 1 = p.length - m by omega] at this
      have htri := SimpleGraph.Connected.dist_triangle hG
        (u := p.getVert (p.length - (m + 1))) (v := p.getVert (p.length - m)) (w := y)
      have hd1 : G.dist (p.getVert (p.length - (m + 1))) (p.getVert (p.length - m)) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr h1
      have := ih (by omega)
      omega
  have hdist_eq : ∀ k ≤ p.length, G.dist x (p.getVert k) = k := by
    intro k hk
    have h1 := hdist_le k hk
    have h2 := hdist_rem (p.length - k) (by omega)
    rw [show p.length - (p.length - k) = k by omega] at h2
    have htri := SimpleGraph.Connected.dist_triangle hG (u := x) (v := p.getVert k) (w := y)
    omega
  let v0 := p.getVert 0
  let v1 := p.getVert 1
  let v2 := p.getVert 2
  let v3 := p.getVert 3
  have hd0 : G.dist x v0 = 0 := hdist_eq 0 (by omega)
  have hd1 : G.dist x v1 = 1 := hdist_eq 1 (by omega)
  have hd2 : G.dist x v2 = 2 := hdist_eq 2 (by omega)
  have hd3 : G.dist x v3 = 3 := hdist_eq 3 (by omega)
  have h01 : G.Adj v0 v1 := p.adj_getVert_succ (i := 0) (by omega)
  have h12 : G.Adj v1 v2 := p.adj_getVert_succ (i := 1) (by omega)
  have h23 : G.Adj v2 v3 := p.adj_getVert_succ (i := 2) (by omega)
  have hnot_adj : ∀ a b : α, G.dist x a + 2 ≤ G.dist x b → ¬ G.Adj a b := by
    intro a b hgap hadj
    have htri := SimpleGraph.Connected.dist_triangle hG (u := x) (v := a) (w := b)
    have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    omega
  have hn02 : ¬ G.Adj v0 v2 := hnot_adj v0 v2 (by omega)
  have hn03 : ¬ G.Adj v0 v3 := hnot_adj v0 v3 (by omega)
  have hn13 : ¬ G.Adj v1 v3 := hnot_adj v1 v3 (by omega)
  let S : Finset α := {v0, v1, v2, v3}
  have hS_card : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rw [h] at hd0 <;> omega),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_⟩ <;> intro h <;> rw [h] at hd1 <;> omega),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; intro h; rw [h] at hd2; omega),
        Finset.card_singleton]
  have hS_conn : (G.induce (S : Set α)).Connected := by
    have : Nonempty (S : Set α) := ⟨⟨v0, by simp [S]⟩⟩
    have r01 : (G.induce (S : Set α)).Reachable ⟨v0, by simp [S]⟩ ⟨v1, by simp [S]⟩ :=
      (show (G.induce (S : Set α)).Adj ⟨v0, by simp [S]⟩ ⟨v1, by simp [S]⟩ from h01).reachable
    have r12 : (G.induce (S : Set α)).Reachable ⟨v1, by simp [S]⟩ ⟨v2, by simp [S]⟩ :=
      (show (G.induce (S : Set α)).Adj ⟨v1, by simp [S]⟩ ⟨v2, by simp [S]⟩ from h12).reachable
    have r23 : (G.induce (S : Set α)).Reachable ⟨v2, by simp [S]⟩ ⟨v3, by simp [S]⟩ :=
      (show (G.induce (S : Set α)).Adj ⟨v2, by simp [S]⟩ ⟨v3, by simp [S]⟩ from h23).reachable
    have hto0 : ∀ z : (S : Set α), (G.induce (S : Set α)).Reachable ⟨v0, by simp [S]⟩ z := by
      intro z
      have hz : z.val = v0 ∨ z.val = v1 ∨ z.val = v2 ∨ z.val = v3 := by simpa [S] using z.property
      rcases hz with hz | hz | hz | hz
      · exact (show z = ⟨v0, by simp [S]⟩ from Subtype.ext hz) ▸ Reachable.refl _
      · exact (show z = ⟨v1, by simp [S]⟩ from Subtype.ext hz) ▸ r01
      · exact (show z = ⟨v2, by simp [S]⟩ from Subtype.ext hz) ▸ r01.trans r12
      · exact (show z = ⟨v3, by simp [S]⟩ from Subtype.ext hz) ▸ (r01.trans r12).trans r23
    exact ⟨fun a b => (hto0 a).symm.trans (hto0 b)⟩
  have hS_bip : (G.induce (S : Set α)).IsBipartite := by
    refine ⟨Coloring.mk (fun z => if z.val = v0 ∨ z.val = v2 then (0 : Fin 2) else 1) ?_⟩
    intro a b hab
    have ha : a.val = v0 ∨ a.val = v1 ∨ a.val = v2 ∨ a.val = v3 := by simpa [S] using a.property
    have hb : b.val = v0 ∨ b.val = v1 ∨ b.val = v2 ∨ b.val = v3 := by simpa [S] using b.property
    have hne : ∀ {u w : α}, G.dist x u ≠ G.dist x w → u ≠ w := fun h heq => h (congrArg _ heq)
    have hne01 : v0 ≠ v1 := hne (by omega)
    have hne02 : v0 ≠ v2 := hne (by omega)
    have hne03 : v0 ≠ v3 := hne (by omega)
    have hne12 : v1 ≠ v2 := hne (by omega)
    have hne13 : v1 ≠ v3 := hne (by omega)
    have hne23 : v2 ≠ v3 := hne (by omega)
    change G.Adj a.val b.val at hab
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;> rw [ha, hb] at hab
    · exact (hab.ne rfl).elim
    · simp [ha, hb, hne01.symm, hne12]
    · exact (hn02 hab).elim
    · exact (hn03 hab).elim
    · simp [ha, hb, hne01.symm, hne12]
    · exact (hab.ne rfl).elim
    · simp [ha, hb, hne01.symm, hne12]
    · exact (hn13 hab).elim
    · exact (hn02 hab.symm).elim
    · simp [ha, hb, hne01.symm, hne12]
    · exact (hab.ne rfl).elim
    · simp [ha, hb, hne03.symm, hne23.symm]
    · exact (hn03 hab.symm).elim
    · exact (hn13 hab.symm).elim
    · simp [ha, hb, hne03.symm, hne23.symm]
    · exact (hab.ne rfl).elim
  exact ⟨S, by omega, hS_conn, hS_bip⟩

omit [Fintype α] in
/-- Helper: in a claw-free graph, every induced bipartite subgraph has maximum degree `≤ 2`. -/
private lemma deg_le_two_of_bip_clawfree (G : SimpleGraph α) (hcf : IsClawFree G)
    (B : Finset α) [DecidableRel (G.induce (B : Set α)).Adj]
    (hbip : (G.induce (B : Set α)).IsBipartite) :
    ∀ u : (B : Set α), (G.induce (B : Set α)).degree u ≤ 2 := by
  intro u
  by_contra hgt
  have h3 : 3 ≤ ((G.induce (B : Set α)).neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨a, ha, s1, hs1_sub, ha_not, hs1_card⟩ :
      ∃ a ∈ (G.induce (B : Set α)).neighborFinset u,
        ∃ s1 ⊆ (G.induce (B : Set α)).neighborFinset u, a ∉ s1 ∧ 2 ≤ s1.card := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < ((G.induce (B : Set α)).neighborFinset u).card)
    exact ⟨a, ha, ((G.induce (B : Set α)).neighborFinset u).erase a,
      Finset.erase_subset _ _, Finset.notMem_erase _ _, by rw [Finset.card_erase_of_mem ha]; omega⟩
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < s1.card)
  have hb_nb := hs1_sub hb
  have hc_nb := hs1_sub hc
  have hab : a ≠ b := fun h => ha_not (h ▸ hb)
  have hac : a ≠ c := fun h => ha_not (h ▸ hc)
  have hua : (G.induce (B : Set α)).Adj u a := (SimpleGraph.mem_neighborFinset _ _ _).mp ha
  have hub : (G.induce (B : Set α)).Adj u b := (SimpleGraph.mem_neighborFinset _ _ _).mp hb_nb
  have huc : (G.induce (B : Set α)).Adj u c := (SimpleGraph.mem_neighborFinset _ _ _).mp hc_nb
  obtain ⟨col⟩ := hbip
  have hcol_same : ∀ x y : (B : Set α), (G.induce (B : Set α)).Adj u x →
      (G.induce (B : Set α)).Adj u y → col x = col y := by
    intro x y hux huy
    have hx := col.valid hux
    have hy := col.valid huy
    have : ∀ p q r : Fin 2, p ≠ q → p ≠ r → q = r := by decide
    exact this (col u) (col x) (col y) hx hy
  have hno_ab : ¬ G.Adj a.val b.val := fun h => col.valid (show (G.induce (B : Set α)).Adj a b from h) (hcol_same a b hua hub)
  have hno_ac : ¬ G.Adj a.val c.val := fun h => col.valid (show (G.induce (B : Set α)).Adj a c from h) (hcol_same a c hua huc)
  have hno_bc : ¬ G.Adj b.val c.val := fun h => col.valid (show (G.induce (B : Set α)).Adj b c from h) (hcol_same b c hub huc)
  rcases hcf u.val a.val b.val c.val hua hub huc
      (fun h => hab (Subtype.ext h)) (fun h => hac (Subtype.ext h)) (fun h => hbc (Subtype.ext h)) with
    h | h | h
  · exact hno_ab h
  · exact hno_ac h
  · exact hno_bc h

/-- Helper: any finite connected graph `H` on `m ≥ 4` vertices with `Δ(H) ≤ 2` is either
an induced path `P_m` or an induced cycle `C_m`. -/
private lemma connected_max_deg_le_two_path_or_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H.Connected)
    (h4 : 4 ≤ Fintype.card V) (hdeg : ∀ u : V, H.degree u ≤ 2) :
    (∃ f : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), H.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨
    (∃ f : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), H.Adj (f i) (f j) ↔
        (i.val + 1) % Fintype.card V = j.val ∨ (j.val + 1) % Fintype.card V = i.val) := by
  classical
  -- Maximize the length of a `Nodup` nonempty `List.IsChain H.Adj` list.
  -- Since `l.Nodup`, `l.length ≤ Fintype.card V`.
  have hex_max : ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ l.IsChain H.Adj ∧
      ∀ l' : List V, l' ≠ [] → l'.Nodup → l'.IsChain H.Adj → l'.length ≤ l.length := by
    let P : ℕ → Prop := fun k => ∃ l : List V, l.length = k ∧ l ≠ [] ∧ l.Nodup ∧ l.IsChain H.Adj
    have hP1 : P 1 := by
      obtain ⟨v0⟩ := hH.nonempty
      exact ⟨[v0], rfl, by simp, List.nodup_singleton v0, by simp⟩
    have hPbdd : ∀ k, P k → k ≤ Fintype.card V := by
      rintro k ⟨l, rfl, _, hnd, _⟩
      have := l.toFinset_card_of_nodup hnd
      have hle := Finset.card_le_univ l.toFinset
      omega
    let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter P
    have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP1⟩⟩
    obtain ⟨kmax, hk_mem, hk_max⟩ := S.exists_max_image id hS_ne
    obtain ⟨l, hl_len, hl_ne, hl_nd, hl_ch⟩ := (Finset.mem_filter.mp hk_mem).2
    refine ⟨l, hl_ne, hl_nd, hl_ch, fun l' h1 h2 h3 => ?_⟩
    have hlen' : l'.length ≤ Fintype.card V := hPbdd l'.length ⟨l', rfl, h1, h2, h3⟩
    have hmem' : l'.length ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ⟨l', rfl, h1, h2, h3⟩⟩
    have := hk_max l'.length hmem'
    dsimp at this; omega
  obtain ⟨l, hl_ne, hl_nd, hl_ch, hl_max⟩ := hex_max
  -- Consecutive elements of `l` are adjacent in `H`.
  have hadj_succ : ∀ i : ℕ, (hi : i + 1 < l.length) →
      H.Adj (l[i]'(by omega)) (l[i + 1]'hi) := by
    intro i hi
    exact List.isChain_iff_getElem.mp hl_ch i hi
  -- Every neighbor of `l[0]` is in `l`.
  have hnb_head : ∀ w : V, H.Adj (l[0]'(List.length_pos_of_ne_nil hl_ne)) w → w ∈ l := by
    intro w hw
    by_contra hw_not
    have hnd' : (w :: l).Nodup := List.nodup_cons.mpr ⟨hw_not, hl_nd⟩
    have hch' : (w :: l).IsChain H.Adj := by
      cases hl_eq : l with
      | nil => exact (hl_ne hl_eq).elim
      | cons a t =>
        rw [List.isChain_cons_cons]
        have hwa : H.Adj w a := by
          have : l[0]'(List.length_pos_of_ne_nil hl_ne) = a := by simp [hl_eq]
          rw [this] at hw; exact hw.symm
        exact ⟨hwa, hl_eq ▸ hl_ch⟩
    have := hl_max (w :: l) (by simp) hnd' hch'
    simp at this
  -- Every neighbor of `l[l.length - 1]` is in `l`.
  have hnb_last : ∀ w : V, H.Adj (l[l.length - 1]'(by have := List.length_pos_of_ne_nil hl_ne; omega)) w → w ∈ l := by
    intro w hw
    by_contra hw_not
    have hnd' : (l ++ [w]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hl_nd, List.nodup_singleton w, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; intro h; exact hw_not (h ▸ ha)⟩
    have hch' : (l ++ [w]).IsChain H.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < l.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact hadj_succ i hlt
      · have hi_eq : i = l.length - 1 := by omega
        subst hi_eq
        have hpos : 0 < l.length := List.length_pos_of_ne_nil hl_ne
        rw [List.getElem_append_left (by omega)]
        have h2 : (l ++ [w])[l.length - 1 + 1]'(by simp; omega) = w := by
          rw [List.getElem_append_right (by omega)]
          simp [show l.length - 1 + 1 - l.length = 0 by omega]
        rw [h2]; exact hw
    have := hl_max (l ++ [w]) (by simp) hnd' hch'
    simp at this
  -- Every internal vertex `l[i]` (`0 < i < l.length - 1`) has ONLY neighbors `l[i-1]` and `l[i+1]`.
  have hnb_int : ∀ (i : ℕ) (hi0 : 0 < i) (hi1 : i + 1 < l.length) (w : V),
      H.Adj (l[i]'(by omega)) w → w = l[i - 1]'(by omega) ∨ w = l[i + 1]'hi1 := by
    intro i hi0 hi1 w hw
    by_contra hneither; push Not at hneither
    have hprev : H.Adj (l[i]'(by omega)) (l[i - 1]'(by omega)) := by
      have h1 := hadj_succ (i - 1) (by omega)
      have heq : l[i - 1 + 1]'(by omega) = l[i]'(by omega) := by congr 1; omega
      rw [heq] at h1
      exact h1.symm
    have hnext : H.Adj (l[i]'(by omega)) (l[i + 1]'hi1) := hadj_succ i hi1
    have hne_pn : l[i - 1]'(by omega) ≠ l[i + 1]'hi1 := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hl_nd).mp heq
      omega
    have hsub : ({l[i - 1]'(by omega), l[i + 1]'hi1, w} : Finset V) ⊆
        H.neighborFinset (l[i]'(by omega)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl | rfl
      · exact hprev
      · exact hnext
      · exact hw
    have hcard3 : ({l[i - 1]'(by omega), l[i + 1]'hi1, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_pn, Ne.symm hneither.1]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hneither.2]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [hcard3, SimpleGraph.card_neighborFinset_eq_degree] at hle
    have := hdeg (l[i]'(by omega)); omega
  -- Every neighbor of any vertex in `l` is in `l`.
  have hclosed : ∀ u ∈ l, ∀ w : V, H.Adj u w → w ∈ l := by
    intro u hu w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    by_cases hi0 : i = 0
    · subst hi0; exact hnb_head w hw
    · by_cases hi1 : i + 1 < l.length
      · rcases hnb_int i (by omega) hi1 w hw with rfl | rfl
        · exact List.getElem_mem _
        · exact List.getElem_mem _
      · have : i = l.length - 1 := by omega
        subst this; exact hnb_last w hw
  -- Since `H` is connected, every `v : V` belongs to `l`.
  have hall : ∀ v : V, v ∈ l := by
    intro v
    have h0 : l[0]'(List.length_pos_of_ne_nil hl_ne) ∈ l := List.getElem_mem _
    obtain ⟨p⟩ := hH (l[0]'(List.length_pos_of_ne_nil hl_ne)) v
    have hwalk : ∀ {a b : V} (q : H.Walk a b), a ∈ l → b ∈ l := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a₁ b₁ c₁ h1 _ ih => intro ha; exact ih (hclosed a₁ ha b₁ h1)
    exact hwalk p h0
  -- Hence `l.length = Fintype.card V`.
  have hlen_eq : l.length = Fintype.card V := by
    have h1 := l.toFinset_card_of_nodup hl_nd
    have h2 : l.toFinset = Finset.univ := by
      ext v; simp [hall v]
    rw [h2, Finset.card_univ] at h1; exact h1.symm
  -- Build equivalence `f : Fin (Fintype.card V) ≃ V` from `l`.
  let f_fun : Fin (Fintype.card V) → V := fun i => l[i.val]'(by omega)
  have hf_inj : Function.Injective f_fun := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hl_nd).mp hij)
  let f : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f_fun ((Fintype.bijective_iff_injective_and_card f_fun).mpr ⟨hf_inj, by simp⟩)
  have hf_apply : ∀ i : Fin (Fintype.card V), f i = l[i.val]'(by omega) := fun _ => rfl
  -- Now split on whether `H.Adj (f 0) (f (m - 1))`.
  by_cases hend : H.Adj (f ⟨0, by omega⟩) (f ⟨Fintype.card V - 1, by omega⟩)
  · -- Cycle `C_m`
    right; refine ⟨f, fun i j => ?_⟩
    constructor
    · intro hadj
      by_cases hi0 : i.val = 0
      · -- `i = 0`: `j` is either `1` or `m - 1` (if `0 < j < m - 1`, `hnb_int` gives `i = j - 1` or `i = j + 1`, so `j = 1`)
        by_cases hj0 : j.val = 0
        · exact (hadj.ne (congrArg f (Fin.ext (hi0.trans hj0.symm)))).elim
        · by_cases hj_last : j.val = Fintype.card V - 1
          · right; rw [hi0, hj_last, show Fintype.card V - 1 + 1 = Fintype.card V by omega, Nat.mod_self]
          · rcases hnb_int j.val (by omega) (by omega) (f i) hadj.symm with h | h
            · have := (List.Nodup.getElem_inj_iff hl_nd).mp h
              left; rw [hi0, Nat.mod_eq_of_lt (by omega)]; omega
            · have := (List.Nodup.getElem_inj_iff hl_nd).mp h
              omega
      · by_cases hi_last : i.val = Fintype.card V - 1
        · by_cases hj0 : j.val = 0
          · left; rw [hi_last, hj0, show Fintype.card V - 1 + 1 = Fintype.card V by omega, Nat.mod_self]
          · by_cases hj_last : j.val = Fintype.card V - 1
            · exact (hadj.ne (congrArg f (Fin.ext (hi_last.trans hj_last.symm)))).elim
            · rcases hnb_int j.val (by omega) (by omega) (f i) hadj.symm with h | h
              · have := (List.Nodup.getElem_inj_iff hl_nd).mp h; omega
              · have := (List.Nodup.getElem_inj_iff hl_nd).mp h
                right; rw [hi_last]
                rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rcases hnb_int i.val (by omega) (by omega) (f j) hadj with h | h
          · have := (List.Nodup.getElem_inj_iff hl_nd).mp h
            right; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have := (List.Nodup.getElem_inj_iff hl_nd).mp h
            left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · intro hmod
      rcases hmod with h | h
      · by_cases hi_last : i.val = Fintype.card V - 1
        · have hj0 : j.val = 0 := by
            rw [hi_last, show Fintype.card V - 1 + 1 = Fintype.card V by omega, Nat.mod_self] at h
            exact h.symm
          have hi_eq : i = ⟨Fintype.card V - 1, by omega⟩ := Fin.ext hi_last
          have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hi_eq, hj_eq]; exact hend.symm
        · have hj_eq : j.val = i.val + 1 := by
            rw [Nat.mod_eq_of_lt (by omega)] at h; exact h.symm
          have := hadj_succ i.val (by omega)
          simpa [hf_apply, hj_eq] using this
      · by_cases hj_last : j.val = Fintype.card V - 1
        · have hi0 : i.val = 0 := by
            rw [hj_last, show Fintype.card V - 1 + 1 = Fintype.card V by omega, Nat.mod_self] at h
            exact h.symm
          have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          have hj_eq : j = ⟨Fintype.card V - 1, by omega⟩ := Fin.ext hj_last
          rw [hi_eq, hj_eq]; exact hend
        · have hi_eq : i.val = j.val + 1 := by
            rw [Nat.mod_eq_of_lt (by omega)] at h; exact h.symm
          have := hadj_succ j.val (by omega)
          simpa [hf_apply, hi_eq] using this.symm
  · -- Path `P_m`
    left; refine ⟨f, fun i j => ?_⟩
    constructor
    · intro hadj
      by_cases hi0 : i.val = 0
      · by_cases hj0 : j.val = 0
        · exact (hadj.ne (congrArg f (Fin.ext (hi0.trans hj0.symm)))).elim
        · by_cases hj_last : j.val = Fintype.card V - 1
          · exact (hend (by
              have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
              have hj_eq : j = ⟨Fintype.card V - 1, by omega⟩ := Fin.ext hj_last
              rwa [hi_eq, hj_eq] at hadj)).elim
          · rcases hnb_int j.val (by omega) (by omega) (f i) hadj.symm with h | h
            · have := (List.Nodup.getElem_inj_iff hl_nd).mp h; left; omega
            · have := (List.Nodup.getElem_inj_iff hl_nd).mp h; omega
      · by_cases hi_last : i.val = Fintype.card V - 1
        · by_cases hj0 : j.val = 0
          · exact (hend (by
              have hi_eq : i = ⟨Fintype.card V - 1, by omega⟩ := Fin.ext hi_last
              have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
              rw [hi_eq, hj_eq] at hadj; exact hadj.symm)).elim
          · by_cases hj_last : j.val = Fintype.card V - 1
            · exact (hadj.ne (congrArg f (Fin.ext (hi_last.trans hj_last.symm)))).elim
            · rcases hnb_int j.val (by omega) (by omega) (f i) hadj.symm with h | h
              · have := (List.Nodup.getElem_inj_iff hl_nd).mp h; omega
              · have := (List.Nodup.getElem_inj_iff hl_nd).mp h; right; omega
        · rcases hnb_int i.val (by omega) (by omega) (f j) hadj with h | h
          · have := (List.Nodup.getElem_inj_iff hl_nd).mp h; right; omega
          · have := (List.Nodup.getElem_inj_iff hl_nd).mp h; left; omega
    · intro hstep
      rcases hstep with h | h
      · have := hadj_succ i.val (by omega)
        simpa [hf_apply, h] using this
      · have := hadj_succ j.val (by omega)
        simpa [hf_apply, h] using this.symm

/-- Helper: in a finite bipartite cycle `C_m`, `m` is even. -/
private lemma even_of_bipartite_cycle {V : Type*} [Fintype V] (H : SimpleGraph V)
    (hbip : H.IsBipartite) (h3 : 3 ≤ Fintype.card V)
    (f : Fin (Fintype.card V) ≃ V)
    (hf : ∀ i j : Fin (Fintype.card V), H.Adj (f i) (f j) ↔
      (i.val + 1) % Fintype.card V = j.val ∨ (j.val + 1) % Fintype.card V = i.val) :
    Fintype.card V % 2 = 0 := by
  obtain ⟨col⟩ := hbip
  -- `col (f k)` alternates with parity of `k`.
  have halt : ∀ k : ℕ, (hk : k < Fintype.card V) →
      col (f ⟨k, hk⟩) = if k % 2 = 0 then col (f ⟨0, by omega⟩) else col (f ⟨0, by omega⟩) + 1 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hadj : H.Adj (f ⟨m, by omega⟩) (f ⟨m + 1, hm⟩) :=
        (hf ⟨m, by omega⟩ ⟨m + 1, hm⟩).mpr (Or.inl (Nat.mod_eq_of_lt hm))
      have hne := col.valid hadj
      rw [ih (by omega)] at hne
      generalize col (f ⟨0, by omega⟩) = c0 at hne ⊢
      generalize col (f ⟨m + 1, hm⟩) = c1 at hne ⊢
      by_cases hpar : m % 2 = 0
      · have hpar1 : (m + 1) % 2 ≠ 0 := by omega
        simp only [hpar, ↓reduceIte] at hne
        simp only [hpar1, ↓reduceIte]
        fin_cases c0 <;> fin_cases c1 <;> simp_all
      · have hpar1 : (m + 1) % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte] at hne
        simp only [hpar1, ↓reduceIte]
        fin_cases c0 <;> fin_cases c1 <;> simp_all
  have hadj_wrap : H.Adj (f ⟨Fintype.card V - 1, by omega⟩) (f ⟨0, by omega⟩) :=
    (hf ⟨Fintype.card V - 1, by omega⟩ ⟨0, by omega⟩).mpr
      (Or.inl (by rw [show Fintype.card V - 1 + 1 = Fintype.card V by omega, Nat.mod_self]))
  have hne := col.valid hadj_wrap
  rw [halt (Fintype.card V - 1) (by omega)] at hne
  by_contra hodd
  have hpar : (Fintype.card V - 1) % 2 = 0 := by omega
  simp only [hpar, ↓reduceIte] at hne
  exact hne rfl

omit [Fintype α] in
/-- Helper: every `y ∉ B` with a neighbor in a maximum-cardinality connected induced bipartite
set `B` sees BOTH colors of any 2-coloring `cB` of `G[B]`. -/
private lemma nb_sees_both_colors_of_max_conn_bip (G : SimpleGraph α)
    (B : Finset α) (hB_conn : (G.induce (B : Set α)).Connected)
    (cB : (G.induce (B : Set α)).Coloring (Fin 2))
    (hB_max : ∀ S : Finset α, (G.induce (S : Set α)).Connected →
      (G.induce (S : Set α)).IsBipartite → S.card ≤ B.card)
    (y : α) (hyB : y ∉ B) (hex : ∃ u ∈ B, G.Adj u y) :
    ∀ col : Fin 2, ∃ u : (B : Set α), cB u = col ∧ G.Adj u.val y := by
  classical
  obtain ⟨u0, hu0B, hu0y⟩ := hex
  intro col
  by_contra hnone; push Not at hnone
  have hconn' : (G.induce ((insert y B : Finset α) : Set α)).Connected := by
    have : Nonempty ((insert y B : Finset α) : Set α) := ⟨⟨u0, by simp [hu0B]⟩⟩
    have hlift : ∀ (x z : (B : Set α)),
        (G.induce ((insert y B : Finset α) : Set α)).Reachable
          ⟨x.val, by simp⟩ ⟨z.val, by simp⟩ := by
      intro x z
      obtain ⟨p⟩ := hB_conn x z
      induction p with
      | nil => exact Reachable.refl _
      | @cons a₁ b₁ c₁ h1 _ ih =>
        exact (show (G.induce ((insert y B : Finset α) : Set α)).Adj
          ⟨a₁.val, by simp⟩ ⟨b₁.val, by simp⟩ from h1).reachable.trans ih
    have htoB : ∀ x : ((insert y B : Finset α) : Set α),
        ∃ z : (B : Set α), (G.induce ((insert y B : Finset α) : Set α)).Reachable x ⟨z.val, by simp⟩ := by
      intro x
      have hx : x.val = y ∨ x.val ∈ B := by simpa using x.property
      rcases hx with hx | hx
      · exact ⟨⟨u0, hu0B⟩, (show (G.induce ((insert y B : Finset α) : Set α)).Adj x ⟨u0, by simp [hu0B]⟩
          from by change G.Adj x.val u0; rw [hx]; exact hu0y.symm).reachable⟩
      · exact ⟨⟨x.val, hx⟩, Reachable.refl _⟩
    exact ⟨fun x z => by
      obtain ⟨bx, hbx⟩ := htoB x; obtain ⟨bz, hbz⟩ := htoB z
      exact hbx.trans ((hlift bx bz).trans hbz.symm)⟩
  have hbip' : (G.induce ((insert y B : Finset α) : Set α)).IsBipartite := by
    refine ⟨Coloring.mk (fun x => if hx : x.val ∈ B then cB ⟨x.val, hx⟩ else col) ?_⟩
    intro x z hxz
    by_cases hx : x.val ∈ B
    · by_cases hz : z.val ∈ B
      · simp only [hx, hz, ↓reduceDIte]
        exact cB.valid (show (G.induce (B : Set α)).Adj ⟨x.val, hx⟩ ⟨z.val, hz⟩ from hxz)
      · have hzy : z.val = y := by simpa [hz] using z.property
        simp only [hx, hz, ↓reduceDIte]
        intro heq
        exact hnone ⟨x.val, hx⟩ heq (by change G.Adj x.val z.val at hxz; rwa [hzy] at hxz)
    · by_cases hz : z.val ∈ B
      · have hxy : x.val = y := by simpa [hx] using x.property
        simp only [hx, hz, ↓reduceDIte]
        intro heq
        exact hnone ⟨z.val, hz⟩ heq.symm (by change G.Adj x.val z.val at hxz; rw [hxy] at hxz; exact hxz.symm)
      · have hxy : x.val = y := by simpa [hx] using x.property
        have hzy : z.val = y := by simpa [hz] using z.property
        exact (hxz.ne (Subtype.ext (hxy.trans hzy.symm))).elim
  have hle := hB_max (insert y B) hconn' hbip'
  rw [Finset.card_insert_of_notMem hyB] at hle
  omega

/-- Main theorem of Part 5:
In a finite connected claw-free graph `G` with `rad(G) = 3`, either
`connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G`, OR `G` contains an induced
odd cycle `C_L` (`L ≥ 5`, `L` odd) such that every connected induced bipartite subgraph of `G`
has cardinality `≤ L - 1` (and `L - 1 ≤ largestInducedBipartiteSubgraphSize G`). -/
theorem exists_induced_odd_cycle_or_done [Nontrivial α] (G : SimpleGraph α)
    (hG : G.Connected) (hcf : IsClawFree G) (hr3 : G.radius.toNat = 3) :
    connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G ∨
    ∃ (L : ℕ) (c : Fin L → α),
      HasInducedOddCycle G L c ∧
      L - 1 ≤ largestInducedBipartiteSubgraphSize G ∧
      (∀ S : Finset α, (G.induce (S : Set α)).Connected →
        (G.induce (S : Set α)).IsBipartite → S.card ≤ L - 1) := by
  classical
  -- Take a maximum-cardinality connected induced bipartite Finset `B`.
  obtain ⟨S0, hS0_card, hS0_conn, hS0_bip⟩ := exists_conn_bip_card_ge_four G hG hr3
  let good : Finset (Finset α) := Finset.univ.filter fun S =>
    (G.induce (S : Set α)).Connected ∧ (G.induce (S : Set α)).IsBipartite
  have hgood_ne : good.Nonempty := ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0_conn, hS0_bip⟩⟩
  obtain ⟨B, hB_mem, hB_max_good⟩ := good.exists_max_image Finset.card hgood_ne
  have hB_conn : (G.induce (B : Set α)).Connected := (Finset.mem_filter.mp hB_mem).2.1
  have hB_bip : (G.induce (B : Set α)).IsBipartite := (Finset.mem_filter.mp hB_mem).2.2
  have hB_max : ∀ S : Finset α, (G.induce (S : Set α)).Connected →
      (G.induce (S : Set α)).IsBipartite → S.card ≤ B.card :=
    fun S h1 h2 => hB_max_good S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
  have hB_ge4 : 4 ≤ B.card := by
    have := hB_max S0 hS0_conn hS0_bip; omega
  have hB_le_b : B.card ≤ largestInducedBipartiteSubgraphSize G :=
    card_le_largestBip G B hB_bip
  have hcardB : Fintype.card (B : Set α) = B.card := by simp
  have hdegB : ∀ u : (B : Set α), (G.induce (B : Set α)).degree u ≤ 2 :=
    deg_le_two_of_bip_clawfree G hcf B hB_bip
  -- `G[B]` is either an induced path `P_m` or an induced even cycle `C_m` (`m = B.card ≥ 4`).
  rcases connected_max_deg_le_two_path_or_cycle (G.induce (B : Set α)) hB_conn (by omega) hdegB with
    ⟨f, hf⟩ | ⟨f, hf⟩
  · -- Case 1: `G[B]` is an induced path `P_m` (`m = Fintype.card B = B.card ≥ 4`).
    let m := Fintype.card (B : Set α)
    have hm4 : 4 ≤ m := by omega
    let v : Fin m → α := fun i => (f i).val
    have hv_mem : ∀ i : Fin m, v i ∈ B := fun i => (f i).property
    have hv_inj : Function.Injective v := fun i j h => f.injective (Subtype.ext h)
    have hv_adj : ∀ i j : Fin m, G.Adj (v i) (v j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
      fun i j => hf i j
    have hv_surj : ∀ u ∈ B, ∃ i : Fin m, v i = u := fun u hu =>
      ⟨f.symm ⟨u, hu⟩, congrArg Subtype.val (f.apply_symm_apply ⟨u, hu⟩)⟩
    -- Standard 2-coloring of `P_m`: `i ↦ i.val % 2`.
    let cB : (G.induce (B : Set α)).Coloring (Fin 2) :=
      Coloring.mk (fun x => if (f.symm x).val % 2 = 0 then (0 : Fin 2) else 1) (by
        intro x y hxy
        have h1 : (G.induce (B : Set α)).Adj (f (f.symm x)) (f (f.symm y)) := by simpa using hxy
        have hstep := (hf (f.symm x) (f.symm y)).mp h1
        rcases hstep with h | h <;> (by_cases hp : (f.symm x).val % 2 = 0 <;> simp [hp, show (f.symm y).val % 2 = 0 ↔ ¬ ((f.symm x).val % 2 = 0) by omega]))
    -- Delete the two endpoints `v 0` and `v (m - 1)`.
    let B' : Finset α := (B.erase (v ⟨0, by omega⟩)).erase (v ⟨m - 1, by omega⟩)
    have hB'_sub : B' ⊆ B := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hne_ends : v ⟨0, by omega⟩ ≠ v ⟨m - 1, by omega⟩ := fun h => by
      have := hv_inj h; simp [Fin.ext_iff] at this; omega
    have hB'_card : B'.card + 2 = B.card := by
      have h1 : v ⟨m - 1, by omega⟩ ∈ B.erase (v ⟨0, by omega⟩) :=
        Finset.mem_erase.mpr ⟨hne_ends.symm, hv_mem _⟩
      have hc1 : B'.card + 1 = (B.erase (v ⟨0, by omega⟩)).card := Finset.card_erase_add_one h1
      have hc2 := Finset.card_erase_add_one (hv_mem ⟨0, by omega⟩)
      omega
    have hB'_mem_iff : ∀ i : Fin m, v i ∈ B' ↔ 0 < i.val ∧ i.val < m - 1 := by
      intro i
      simp only [B', Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2, _⟩
        have hi1 : i.val ≠ m - 1 := fun h => h1 (congrArg v (Fin.ext h))
        have hi0 : i.val ≠ 0 := fun h => h2 (congrArg v (Fin.ext h))
        omega
      · intro ⟨h1, h2⟩
        refine ⟨fun h => ?_, fun h => ?_, hv_mem i⟩
        · have := congrArg Fin.val (hv_inj h); dsimp at this; omega
        · have := congrArg Fin.val (hv_inj h); dsimp at this; omega
    have hB'_ne : B'.Nonempty := ⟨v ⟨1, by omega⟩, (hB'_mem_iff ⟨1, by omega⟩).mpr (by dsimp; omega)⟩
    have hB'_conn : (G.induce (B' : Set α)).Connected := by
      have : Nonempty (B' : Set α) := ⟨⟨hB'_ne.choose, hB'_ne.choose_spec⟩⟩
      have hchain : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hk2 : k < m - 1) →
          (G.induce (B' : Set α)).Reachable
            ⟨v ⟨1, by omega⟩, (hB'_mem_iff ⟨1, by omega⟩).mpr (by dsimp; omega)⟩
            ⟨v ⟨k, by omega⟩, (hB'_mem_iff ⟨k, by omega⟩).mpr (by dsimp; omega)⟩ := by
        intro k
        induction k with
        | zero => intro h; omega
        | succ t ih =>
          intro _ ht2
          by_cases ht0 : t = 0
          · subst ht0; exact Reachable.refl _
          · have hadj : (G.induce (B' : Set α)).Adj
                ⟨v ⟨t, by omega⟩, (hB'_mem_iff ⟨t, by omega⟩).mpr (by dsimp; omega)⟩
                ⟨v ⟨t + 1, by omega⟩, (hB'_mem_iff ⟨t + 1, by omega⟩).mpr (by dsimp; omega)⟩ :=
              (hv_adj ⟨t, by omega⟩ ⟨t + 1, by omega⟩).mpr (Or.inl rfl)
            exact (ih (by omega) (by omega)).trans hadj.reachable
      have hto1 : ∀ x : (B' : Set α),
          (G.induce (B' : Set α)).Reachable
            ⟨v ⟨1, by omega⟩, (hB'_mem_iff ⟨1, by omega⟩).mpr (by dsimp; omega)⟩ x := by
        intro x
        obtain ⟨i, hi⟩ := hv_surj x.val (hB'_sub x.property)
        have hib : 0 < i.val ∧ i.val < m - 1 := (hB'_mem_iff i).mp (hi ▸ x.property)
        have hreq := hchain i.val (by omega) hib.2
        exact (show x = ⟨v ⟨i.val, by omega⟩, (hB'_mem_iff ⟨i.val, by omega⟩).mpr (by dsimp; omega)⟩ from
          Subtype.ext hi.symm) ▸ hreq
      exact ⟨fun a b => (hto1 a).symm.trans (hto1 b)⟩
    have hB'_dom_B : ∀ u ∈ B, u ∈ B' ∨ ∃ w ∈ B', G.Adj w u := by
      intro u hu
      obtain ⟨i, rfl⟩ := hv_surj u hu
      by_cases hi0 : i.val = 0
      · right; refine ⟨v ⟨1, by omega⟩, (hB'_mem_iff ⟨1, by omega⟩).mpr (by dsimp; omega),
          (hv_adj ⟨1, by omega⟩ i).mpr (Or.inr (by dsimp; omega))⟩
      · by_cases hil : i.val = m - 1
        · right; refine ⟨v ⟨m - 2, by omega⟩, (hB'_mem_iff ⟨m - 2, by omega⟩).mpr (by dsimp; omega),
            (hv_adj ⟨m - 2, by omega⟩ i).mpr (Or.inl (by dsimp; omega))⟩
        · left; exact (hB'_mem_iff i).mpr (by omega)
    -- Check if `B'` dominates all of `N_B`.
    by_cases hdom : ∀ y : α, y ∉ B → (∃ u ∈ B, G.Adj u y) → ∃ w ∈ B', G.Adj w y
    · left; exact two_removal G hG B B' hB'_sub (by omega) hB_bip hB'_conn hB'_ne hB'_dom_B hdom
    · -- Otherwise, some `y ∉ B` has a neighbor in `B` but none in `B'`.
      push Not at hdom
      obtain ⟨y, hyB, hy_nb, hy_not_B'⟩ := hdom
      -- Every neighbor of `y` in `B` must be `v 0` or `v (m - 1)`.
      have hy_sub : ∀ i : Fin m, G.Adj (v i) y → i.val = 0 ∨ i.val = m - 1 := by
        intro i hi
        by_contra hmid; push Not at hmid
        exact hy_not_B' (v i) ((hB'_mem_iff i).mpr (by omega)) hi
      -- `y` sees BOTH colors of `cB` in `B`.
      obtain ⟨u0, hu0_col, hu0_adj⟩ := nb_sees_both_colors_of_max_conn_bip G B hB_conn cB hB_max y hyB hy_nb 0
      obtain ⟨u1, hu1_col, hu1_adj⟩ := nb_sees_both_colors_of_max_conn_bip G B hB_conn cB hB_max y hyB hy_nb 1
      have h0_nb := hy_sub (f.symm u0) (by simpa [v] using hu0_adj)
      have h1_nb := hy_sub (f.symm u1) (by simpa [v] using hu1_adj)
      -- `cB (f 0) = 0`, so `u1` MUST be `f (m - 1)` and `(m - 1) % 2 = 1` (i.e., `m` is even!).
      have hc_eval : ∀ k : Fin m, cB (f k) = if k.val % 2 = 0 then (0 : Fin 2) else 1 := fun k => by
        change (if (f.symm (f k)).val % 2 = 0 then (0 : Fin 2) else 1) = _
        simp
      have hc0 : cB (f ⟨0, by omega⟩) = 0 := by rw [hc_eval]; simp
      have hm_even : m % 2 = 0 := by
        rcases h1_nb with h10 | h1l
        · have : u1 = f ⟨0, by omega⟩ := by
            apply f.symm.injective; simpa using Fin.ext h10
          rw [this, hc0] at hu1_col; exact absurd hu1_col (by decide)
        · have : u1 = f ⟨m - 1, by omega⟩ := by
            apply f.symm.injective; simpa using Fin.ext h1l
          rw [this, hc_eval] at hu1_col
          by_contra hodd
          have hpar : (m - 1) % 2 = 0 := by omega
          simp [hpar] at hu1_col
      have hy_v0 : G.Adj (v ⟨0, by omega⟩) y := by
        rcases h0_nb with h00 | h0l
        · have : u0 = f ⟨0, by omega⟩ := by
            apply f.symm.injective; simpa using Fin.ext h00
          simpa [v, this] using hu0_adj
        · have : u0 = f ⟨m - 1, by omega⟩ := by
            apply f.symm.injective; simpa using Fin.ext h0l
          rw [this, hc_eval] at hu0_col
          have hpar : (m - 1) % 2 ≠ 0 := by omega
          simp [hpar] at hu0_col
      have hy_vl : G.Adj (v ⟨m - 1, by omega⟩) y := by
        rcases h1_nb with h10 | h1l
        · have : u1 = f ⟨0, by omega⟩ := by
            apply f.symm.injective; simpa using Fin.ext h10
          rw [this, hc0] at hu1_col; exact absurd hu1_col (by decide)
        · have : u1 = f ⟨m - 1, by omega⟩ := by
            apply f.symm.injective; simpa using Fin.ext h1l
          simpa [v, this] using hu1_adj
      -- Build the induced odd cycle `C_{m+1}` = `(v 0, v 1, ..., v (m-1), y)`.
      right
      let L := m + 1
      let c : Fin L → α := fun i => if h : i.val < m then v ⟨i.val, h⟩ else y
      refine ⟨L, c, ⟨by omega, by omega, ?_, ?_⟩, by omega, fun S h1 h2 => by have := hB_max S h1 h2; omega⟩
      · intro i j hij
        by_cases hi : i.val < m <;> by_cases hj : j.val < m
        · simp only [c, hi, hj, ↓reduceDIte] at hij
          have := congrArg Fin.val (hv_inj hij); dsimp at this; exact Fin.ext this
        · simp only [c, hi, hj, ↓reduceDIte] at hij
          exact (hyB (hij ▸ hv_mem ⟨i.val, hi⟩)).elim
        · simp only [c, hi, hj, ↓reduceDIte] at hij
          exact (hyB (hij.symm ▸ hv_mem ⟨j.val, hj⟩)).elim
        · exact Fin.ext (by omega)
      · intro i j
        by_cases hi : i.val < m <;> by_cases hj : j.val < m
        · simp only [c, hi, hj, ↓reduceDIte]
          rw [hv_adj ⟨i.val, hi⟩ ⟨j.val, hj⟩]
          constructor
          · rintro (h | h)
            · left; rw [Nat.mod_eq_of_lt (by omega)]; exact h
            · right; rw [Nat.mod_eq_of_lt (by omega)]; exact h
          · rintro (h | h)
            · left; rw [Nat.mod_eq_of_lt (by omega)] at h; exact h
            · right; rw [Nat.mod_eq_of_lt (by omega)] at h; exact h
        · have hj_eq : j.val = m := by omega
          simp only [c, hi, hj, ↓reduceDIte]
          constructor
          · intro hadj
            rcases hy_sub ⟨i.val, hi⟩ hadj with h0 | hl
            · right; rw [hj_eq, show m + 1 = L by rfl, Nat.mod_self]; exact h0.symm
            · left; rw [hl, Nat.mod_eq_of_lt (by omega)]; omega
          · rintro (h | h)
            · have hl : i.val = m - 1 := by
                rw [Nat.mod_eq_of_lt (by omega)] at h; omega
              have : (⟨i.val, hi⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hl
              rw [this]; exact hy_vl
            · have h0 : i.val = 0 := by
                rw [hj_eq, show m + 1 = L by rfl, Nat.mod_self] at h; exact h.symm
              have : (⟨i.val, hi⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext h0
              rw [this]; exact hy_v0
        · have hi_eq : i.val = m := by omega
          simp only [c, hi, hj, ↓reduceDIte]
          constructor
          · intro hadj
            rcases hy_sub ⟨j.val, hj⟩ hadj.symm with h0 | hl
            · left; rw [hi_eq, show m + 1 = L by rfl, Nat.mod_self]; exact h0.symm
            · right; rw [hl, Nat.mod_eq_of_lt (by omega)]; omega
          · rintro (h | h)
            · have h0 : j.val = 0 := by
                rw [hi_eq, show m + 1 = L by rfl, Nat.mod_self] at h; exact h.symm
              have : (⟨j.val, hj⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext h0
              rw [this]; exact hy_v0.symm
            · have hl : j.val = m - 1 := by
                rw [Nat.mod_eq_of_lt (by omega)] at h; omega
              have : (⟨j.val, hj⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext hl
              rw [this]; exact hy_vl.symm
        · have hi_eq : i.val = m := by omega
          have hj_eq : j.val = m := by omega
          simp only [c, hi, hj, ↓reduceDIte]
          constructor
          · intro h; exact (h.ne rfl).elim
          · rintro (h | h) <;> (rw [hi_eq, hj_eq, show m + 1 = L by rfl, Nat.mod_self] at h; omega)
  · -- Case 2: `G[B]` is an induced even cycle `C_m` (`m = Fintype.card B = B.card ≥ 4`).
    let m := Fintype.card (B : Set α)
    have hm4 : 4 ≤ m := by omega
    have hm_even : m % 2 = 0 := even_of_bipartite_cycle (G.induce (B : Set α)) hB_bip (by omega) f hf
    let v : Fin m → α := fun i => (f i).val
    have hv_mem : ∀ i : Fin m, v i ∈ B := fun i => (f i).property
    have hv_inj : Function.Injective v := fun i j h => f.injective (Subtype.ext h)
    have hv_adj : ∀ i j : Fin m, G.Adj (v i) (v j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val := fun i j => hf i j
    have hv_surj : ∀ u ∈ B, ∃ i : Fin m, v i = u := fun u hu =>
      ⟨f.symm ⟨u, hu⟩, congrArg Subtype.val (f.apply_symm_apply ⟨u, hu⟩)⟩
    -- Standard 2-coloring of even cycle `C_m`: `i ↦ i.val % 2`.
    let cB : (G.induce (B : Set α)).Coloring (Fin 2) :=
      Coloring.mk (fun x => if (f.symm x).val % 2 = 0 then (0 : Fin 2) else 1) (by
        intro x y hxy
        have h1 : (G.induce (B : Set α)).Adj (f (f.symm x)) (f (f.symm y)) := by simpa using hxy
        have hstep := (hf (f.symm x) (f.symm y)).mp h1
        have hdiff : (f.symm y).val % 2 ≠ (f.symm x).val % 2 := by
          rcases hstep with h | h
          · by_cases hx : (f.symm x).val + 1 < m
            · rw [Nat.mod_eq_of_lt hx] at h; omega
            · have : (f.symm x).val + 1 = m := by omega
              rw [this, Nat.mod_self] at h; omega
          · by_cases hy : (f.symm y).val + 1 < m
            · rw [Nat.mod_eq_of_lt hy] at h; omega
            · have : (f.symm y).val + 1 = m := by omega
              rw [this, Nat.mod_self] at h; omega
        by_cases hp : (f.symm x).val % 2 = 0 <;> simp [hp, show (f.symm y).val % 2 = 0 ↔ ¬ ((f.symm x).val % 2 = 0) by omega])
    -- Helper: for any edge `(v i, v ((i+1)%m))`, either `two_removal` on `B \ {v i, v (i+1)}`
    -- finishes the proof, OR there exists `y ∉ B` with `N(y) ∩ B = {v i, v ((i+1)%m)}`.
    have hedge_tri : ∀ a : Fin m,
        connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G ∨
        ∃ y : α, y ∉ B ∧ G.Adj (v a) y ∧ G.Adj (v ⟨(a.val + 1) % m, Nat.mod_lt _ (by omega)⟩) y ∧
          ∀ j : Fin m, G.Adj (v j) y → j.val = a.val ∨ j.val = (a.val + 1) % m := by
      intro a
      let a1 : Fin m := ⟨(a.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      have ha_ne : v a ≠ v a1 := fun h => by
        have := congrArg Fin.val (hv_inj h); dsimp [a1] at this
        by_cases hlt : a.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at this; omega
        · rw [show a.val + 1 = m by omega, Nat.mod_self] at this; omega
      let B' : Finset α := (B.erase (v a)).erase (v a1)
      have hB'_sub : B' ⊆ B := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hB'_card : B'.card + 2 = B.card := by
        have h1 : v a1 ∈ B.erase (v a) := Finset.mem_erase.mpr ⟨ha_ne.symm, hv_mem a1⟩
        have hc1 : B'.card + 1 = (B.erase (v a)).card := Finset.card_erase_add_one h1
        have hc2 := Finset.card_erase_add_one (hv_mem a)
        omega
      have hB'_mem_iff : ∀ j : Fin m, v j ∈ B' ↔ j.val ≠ a.val ∧ j.val ≠ a1.val := by
        intro j
        simp only [B', Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2, _⟩
          exact ⟨fun h => h2 (congrArg v (Fin.ext h)), fun h => h1 (congrArg v (Fin.ext h))⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h2 (congrArg Fin.val (hv_inj h)),
                 fun h => h1 (congrArg Fin.val (hv_inj h)), hv_mem j⟩
      -- `B'` is the path `v (a+2), v (a+3), ..., v (a+m-1)` (mod `m`).
      have hidx_mem : ∀ k : ℕ, 2 ≤ k → k < m →
          v ⟨(a.val + k) % m, Nat.mod_lt _ (by omega)⟩ ∈ B' := by
        intro k hk2 hkm
        rw [hB'_mem_iff]
        have h1 : (a.val + k) % m ≠ a.val := by
          intro h
          have : (a.val + k) % m = a.val % m := by rw [h, Nat.mod_eq_of_lt a.isLt]
          have hsub : k % m = 0 := by
            have := Nat.ModEq.add_left_cancel' a.val (show a.val + k ≡ a.val + 0 [MOD m] from this)
            simpa [Nat.ModEq] using this
          rw [Nat.mod_eq_of_lt hkm] at hsub; omega
        have h2 : (a.val + k) % m ≠ (a.val + 1) % m := by
          intro h
          have hsub : (k - 1) % m = 0 := by
            have := Nat.ModEq.add_left_cancel' (a.val + 1)
              (show (a.val + 1) + (k - 1) ≡ (a.val + 1) + 0 [MOD m] from by
                simpa [Nat.ModEq, show a.val + 1 + (k - 1) = a.val + k by omega] using h)
            simpa [Nat.ModEq] using this
          rw [Nat.mod_eq_of_lt (by omega)] at hsub; omega
        exact ⟨h1, h2⟩
      have hB'_ne : B'.Nonempty :=
        ⟨v ⟨(a.val + 2) % m, Nat.mod_lt _ (by omega)⟩, hidx_mem 2 (by omega) (by omega)⟩
      have hB'_conn : (G.induce (B' : Set α)).Connected := by
        have : Nonempty (B' : Set α) := ⟨⟨hB'_ne.choose, hB'_ne.choose_spec⟩⟩
        have hchain : ∀ k : ℕ, (hk2 : 2 ≤ k) → (hkm : k < m) →
            (G.induce (B' : Set α)).Reachable
              ⟨v ⟨(a.val + 2) % m, Nat.mod_lt _ (by omega)⟩, hidx_mem 2 (by omega) (by omega)⟩
              ⟨v ⟨(a.val + k) % m, Nat.mod_lt _ (by omega)⟩, hidx_mem k hk2 hkm⟩ := by
          intro k
          induction k with
          | zero => intro h; omega
          | succ t ih =>
            intro ht2 htm
            by_cases ht_eq : t = 1
            · subst ht_eq; exact Reachable.refl _
            · have hadj : (G.induce (B' : Set α)).Adj
                  ⟨v ⟨(a.val + t) % m, Nat.mod_lt _ (by omega)⟩, hidx_mem t (by omega) (by omega)⟩
                  ⟨v ⟨(a.val + (t + 1)) % m, Nat.mod_lt _ (by omega)⟩, hidx_mem (t + 1) ht2 htm⟩ := by
                change G.Adj (v _) (v _)
                rw [hv_adj]
                left
                dsimp only
                rw [Nat.mod_add_mod, Nat.add_assoc]
              exact (ih (by omega) (by omega)).trans hadj.reachable
        have hto2 : ∀ x : (B' : Set α),
            (G.induce (B' : Set α)).Reachable
              ⟨v ⟨(a.val + 2) % m, Nat.mod_lt _ (by omega)⟩, hidx_mem 2 (by omega) (by omega)⟩ x := by
          intro x
          obtain ⟨j, hj⟩ := hv_surj x.val (hB'_sub x.property)
          have hjb := (hB'_mem_iff j).mp (hj ▸ x.property)
          let k := (j.val + m - a.val) % m
          have hkm : k < m := Nat.mod_lt _ (by omega)
          have hak : (a.val + k) % m = j.val := by
            dsimp [k]
            rw [Nat.add_mod_mod, show a.val + (j.val + m - a.val) = j.val + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
          have hk2 : 2 ≤ k := by
            by_contra hlt
            have : k = 0 ∨ k = 1 := by omega
            rcases this with h0 | h1
            · rw [h0, Nat.add_zero, Nat.mod_eq_of_lt a.isLt] at hak; exact hjb.1 hak.symm
            · rw [h1] at hak; exact hjb.2 hak.symm
          have hreq := hchain k hk2 hkm
          have hxeq : x = ⟨v ⟨(a.val + k) % m, Nat.mod_lt _ (by omega)⟩, hidx_mem k hk2 hkm⟩ :=
            Subtype.ext (by rw [← hj]; congr 1; exact Fin.ext hak.symm)
          exact hxeq ▸ hreq
        exact ⟨fun x y => (hto2 x).symm.trans (hto2 y)⟩
      have hB'_dom_B : ∀ u ∈ B, u ∈ B' ∨ ∃ w ∈ B', G.Adj w u := by
        intro u hu
        obtain ⟨j, rfl⟩ := hv_surj u hu
        by_cases hj1 : j.val = a.val
        · right
          refine ⟨v ⟨(a.val + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩,
            hidx_mem (m - 1) (by omega) (by omega), ?_⟩
          rw [hv_adj]; left
          dsimp only
          rw [Nat.mod_add_mod, show a.val + (m - 1) + 1 = a.val + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt a.isLt, hj1]
        · by_cases hj2 : j.val = a1.val
          · right
            refine ⟨v ⟨(a.val + 2) % m, Nat.mod_lt _ (by omega)⟩,
              hidx_mem 2 (by omega) (by omega), ?_⟩
            rw [hv_adj]; right
            dsimp only
            rw [hj2]; dsimp [a1]
            rw [Nat.mod_add_mod]
          · left; exact (hB'_mem_iff j).mpr ⟨hj1, hj2⟩
      by_cases hdom : ∀ y : α, y ∉ B → (∃ u ∈ B, G.Adj u y) → ∃ w ∈ B', G.Adj w y
      · left; exact two_removal G hG B B' hB'_sub (by omega) hB_bip hB'_conn hB'_ne hB'_dom_B hdom
      · right
        push Not at hdom
        obtain ⟨y, hyB, hy_nb, hy_not_B'⟩ := hdom
        have hy_sub : ∀ j : Fin m, G.Adj (v j) y → j.val = a.val ∨ j.val = a1.val := by
          intro j hj
          by_contra hmid; push Not at hmid
          exact hy_not_B' (v j) ((hB'_mem_iff j).mpr hmid) hj
        -- `v a` and `v a1` are adjacent in `G[B]`, so they have opposite colors under `cB`.
        -- Since `y` sees both colors of `cB` in `B`, `y` must be adjacent to BOTH `v a` and `v a1`!
        have hcol_opp : cB (f a) ≠ cB (f a1) :=
          cB.valid ((hf a a1).mpr (Or.inl rfl))
        obtain ⟨ua, hua_col, hua_adj⟩ := nb_sees_both_colors_of_max_conn_bip G B hB_conn cB hB_max y hyB hy_nb (cB (f a))
        obtain ⟨ua1, hua1_col, hua1_adj⟩ := nb_sees_both_colors_of_max_conn_bip G B hB_conn cB hB_max y hyB hy_nb (cB (f a1))
        have hya : G.Adj (v a) y := by
          rcases hy_sub (f.symm ua) (by simpa [v] using hua_adj) with h | h
          · have : ua = f a := f.symm.injective (by rw [Equiv.symm_apply_apply]; exact Fin.ext h)
            simpa [v, this] using hua_adj
          · have : ua = f a1 := f.symm.injective (by rw [Equiv.symm_apply_apply]; exact Fin.ext h)
            rw [this] at hua_col; exact (hcol_opp hua_col.symm).elim
        have hya1 : G.Adj (v a1) y := by
          rcases hy_sub (f.symm ua1) (by simpa [v] using hua1_adj) with h | h
          · have : ua1 = f a := f.symm.injective (by rw [Equiv.symm_apply_apply]; exact Fin.ext h)
            rw [this] at hua1_col; exact (hcol_opp hua1_col).elim
          · have : ua1 = f a1 := f.symm.injective (by rw [Equiv.symm_apply_apply]; exact Fin.ext h)
            simpa [v, this] using hua1_adj
        exact ⟨y, hyB, hya, hya1, hy_sub⟩
    -- Apply `hedge_tri` to `a = 0` and `a = 1`.
    rcases hedge_tri ⟨0, by omega⟩ with hdone | ⟨y0, hy0B, hy0_0, hy0_1, hy0_sub⟩
    · exact Or.inl hdone
    rcases hedge_tri ⟨1, by omega⟩ with hdone | ⟨y1, hy1B, hy1_1, hy1_2, hy1_sub⟩
    · exact Or.inl hdone
    have hmod1 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
    have hmod2 : (1 + 1) % m = 2 := Nat.mod_eq_of_lt (by omega)
    have hy0_1' : G.Adj (v ⟨1, by omega⟩) y0 := by simpa [hmod1] using hy0_1
    have hy1_2' : G.Adj (v ⟨2, by omega⟩) y1 := by simpa [hmod2] using hy1_2
    have hy0_ne_y1 : y0 ≠ y1 := fun h => by
      have := hy0_sub ⟨2, by omega⟩ (h ▸ hy1_2')
      simp [hmod1] at this
    -- Prove `G.Adj y0 y1`: otherwise `(B \ {v 1}) ∪ {y0, y1}` is a connected induced bipartite
    -- path of size `m + 1 > B.card`, contradicting `hB_max`!
    have hy01_adj : G.Adj y0 y1 := by
      by_contra hnot
      -- Build the path `y0 - v 0 - v (m-1) - ... - v 2 - y1` of size `m + 1`.
      let S : Finset α := insert y0 (insert y1 (B.erase (v ⟨1, by omega⟩)))
      have hy0_not : y0 ∉ insert y1 (B.erase (v ⟨1, by omega⟩)) := by
        simp [hy0_ne_y1, hy0B]
      have hy1_not : y1 ∉ B.erase (v ⟨1, by omega⟩) := by
        simp [hy1B]
      have hS_card : S.card = m + 1 := by
        rw [Finset.card_insert_of_notMem hy0_not, Finset.card_insert_of_notMem hy1_not,
            Finset.card_erase_of_mem (hv_mem ⟨1, by omega⟩)]
        omega
      have hS_conn : (G.induce (S : Set α)).Connected := by
        have hv0S : v ⟨0, by omega⟩ ∈ S := by
          simp only [S, Finset.mem_insert, Finset.mem_erase]
          right; right; exact ⟨fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega, hv_mem _⟩
        have : Nonempty (S : Set α) := ⟨⟨v ⟨0, by omega⟩, hv0S⟩⟩
        have hmem_ge2 : ∀ k : ℕ, (hk2 : 2 ≤ k) → (hkm : k < m) → v ⟨k, hkm⟩ ∈ S := by
          intro k hk2 hkm
          simp only [S, Finset.mem_insert, Finset.mem_erase]
          right; right; exact ⟨fun h => by have := congrArg Fin.val (hv_inj h); dsimp at this; omega, hv_mem _⟩
        have hdown : ∀ k : ℕ, (hk2 : 2 ≤ k) → (hkm : k < m) →
            (G.induce (S : Set α)).Reachable ⟨v ⟨0, by omega⟩, hv0S⟩ ⟨v ⟨k, hkm⟩, hmem_ge2 k hk2 hkm⟩ := by
          -- Induct on `t = m - k` from `1` up to `m - 2`
          have haux : ∀ t : ℕ, (ht1 : 1 ≤ t) → (ht2 : t ≤ m - 2) →
              (G.induce (S : Set α)).Reachable ⟨v ⟨0, by omega⟩, hv0S⟩
                ⟨v ⟨m - t, by omega⟩, hmem_ge2 (m - t) (by omega) (by omega)⟩ := by
            intro t
            induction t with
            | zero => intro h; omega
            | succ r ih =>
              intro _ hr2
              by_cases hr0 : r = 0
              · subst hr0
                exact (show (G.induce (S : Set α)).Adj ⟨v ⟨0, by omega⟩, hv0S⟩
                    ⟨v ⟨m - 1, by omega⟩, hmem_ge2 (m - 1) (by omega) (by omega)⟩ from
                  (hv_adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩).mpr
                    (Or.inr (by rw [show m - 1 + 1 = m by omega, Nat.mod_self]))).reachable
              · have hadj : (G.induce (S : Set α)).Adj
                    ⟨v ⟨m - r, by omega⟩, hmem_ge2 (m - r) (by omega) (by omega)⟩
                    ⟨v ⟨m - (r + 1), by omega⟩, hmem_ge2 (m - (r + 1)) (by omega) (by omega)⟩ :=
                  (hv_adj ⟨m - r, by omega⟩ ⟨m - (r + 1), by omega⟩).mpr
                    (Or.inr (by rw [show m - (r + 1) + 1 = m - r by omega, Nat.mod_eq_of_lt (by omega)]))
                exact (ih (by omega) (by omega)).trans hadj.reachable
          intro k hk2 hkm
          have := haux (m - k) (by omega) (by omega)
          have heq : m - (m - k) = k := by omega
          simpa [heq] using this
        have hto0 : ∀ x : (S : Set α), (G.induce (S : Set α)).Reachable ⟨v ⟨0, by omega⟩, hv0S⟩ x := by
          intro x
          have hx : x.val = y0 ∨ x.val = y1 ∨ (x.val ∈ B ∧ x.val ≠ v ⟨1, by omega⟩) := by
            simpa [S] using x.property
          rcases hx with hx | hx | ⟨hxB, hx1⟩
          · exact (show (G.induce (S : Set α)).Adj ⟨v ⟨0, by omega⟩, hv0S⟩ x from by
              change G.Adj _ x.val; rw [hx]; exact hy0_0).reachable
          · have r2 := hdown 2 (by omega) (by omega)
            have r2y1 : (G.induce (S : Set α)).Adj ⟨v ⟨2, by omega⟩, hmem_ge2 2 (by omega) (by omega)⟩ x := by
              change G.Adj _ x.val; rw [hx]; exact hy1_2'
            exact r2.trans r2y1.reachable
          · obtain ⟨j, hj⟩ := hv_surj x.val hxB
            by_cases hj0 : j.val = 0
            · exact (show x = ⟨v ⟨0, by omega⟩, hv0S⟩ from Subtype.ext (by rw [← hj]; congr 1; exact Fin.ext hj0)) ▸ Reachable.refl _
            · have hj1 : j.val ≠ 1 := fun h => hx1 (by rw [← hj]; congr 1; exact Fin.ext h)
              have rj := hdown j.val (by omega) j.isLt
              exact (show x = ⟨v ⟨j.val, j.isLt⟩, hmem_ge2 j.val (by omega) j.isLt⟩ from Subtype.ext hj.symm) ▸ rj
        exact ⟨fun a b => (hto0 a).symm.trans (hto0 b)⟩
      have hS_bip : (G.induce (S : Set α)).IsBipartite := by
        -- Color `v j ↦ cB (f j)`, `y0 ↦ 1`, `y1 ↦ 1`.
        have hS_cases : ∀ x : (S : Set α), x.val = y0 ∨ x.val = y1 ∨ (x.val ∈ B ∧ x.val ≠ v ⟨1, by omega⟩) :=
          fun x => by simpa [S] using x.property
        have hc_eval : ∀ k : Fin m, cB (f k) = if k.val % 2 = 0 then (0 : Fin 2) else 1 := fun k => by
          change (if (f.symm (f k)).val % 2 = 0 then (0 : Fin 2) else 1) = _
          simp
        refine ⟨Coloring.mk (fun x => if hx : x.val ∈ B then cB ⟨x.val, hx⟩ else (1 : Fin 2)) ?_⟩
        intro a b hab
        by_cases ha : a.val ∈ B <;> by_cases hb : b.val ∈ B
        · simp only [ha, hb, ↓reduceDIte]
          exact cB.valid (show (G.induce (B : Set α)).Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ from hab)
        · simp only [ha, hb, ↓reduceDIte]
          have hb_eq : b.val = y0 ∨ b.val = y1 := by
            rcases hS_cases b with h | h | ⟨h, _⟩
            · exact Or.inl h
            · exact Or.inr h
            · exact (hb h).elim
          have ha_ne1 : a.val ≠ v ⟨1, by omega⟩ := by
            rcases hS_cases a with h | h | ⟨_, h⟩
            · exact (hy0B (h ▸ ha)).elim
            · exact (hy1B (h ▸ ha)).elim
            · exact h
          obtain ⟨j, hj⟩ := hv_surj a.val ha
          have hj1 : j.val ≠ 1 := fun h => ha_ne1 (by rw [← hj]; congr 1; exact Fin.ext h)
          have hc_eq : cB ⟨a.val, ha⟩ = if j.val % 2 = 0 then (0 : Fin 2) else 1 := by
            have : (⟨a.val, ha⟩ : (B : Set α)) = f j := Subtype.ext hj.symm
            rw [this, hc_eval]
          rw [hc_eq]
          rcases hb_eq with hby | hby
          · have hsub := hy0_sub j (by change G.Adj a.val b.val at hab; rwa [← hj, hby] at hab)
            simp [hmod1] at hsub
            rcases hsub with hj0 | hj1'
            · simp [hj0]
            · exact (hj1 hj1').elim
          · have hsub := hy1_sub j (by change G.Adj a.val b.val at hab; rwa [← hj, hby] at hab)
            simp [hmod2] at hsub
            rcases hsub with hj1' | hj2
            · exact (hj1 hj1').elim
            · simp [hj2]
        · simp only [ha, hb, ↓reduceDIte]
          have ha_eq : a.val = y0 ∨ a.val = y1 := by
            rcases hS_cases a with h | h | ⟨h, _⟩
            · exact Or.inl h
            · exact Or.inr h
            · exact (ha h).elim
          have hb_ne1 : b.val ≠ v ⟨1, by omega⟩ := by
            rcases hS_cases b with h | h | ⟨_, h⟩
            · exact (hy0B (h ▸ hb)).elim
            · exact (hy1B (h ▸ hb)).elim
            · exact h
          obtain ⟨j, hj⟩ := hv_surj b.val hb
          have hj1 : j.val ≠ 1 := fun h => hb_ne1 (by rw [← hj]; congr 1; exact Fin.ext h)
          have hc_eq : cB ⟨b.val, hb⟩ = if j.val % 2 = 0 then (0 : Fin 2) else 1 := by
            have : (⟨b.val, hb⟩ : (B : Set α)) = f j := Subtype.ext hj.symm
            rw [this, hc_eval]
          rw [hc_eq]
          rcases ha_eq with hay | hay
          · have hsub := hy0_sub j (by change G.Adj a.val b.val at hab; rw [← hj, hay] at hab; exact hab.symm)
            simp [hmod1] at hsub
            rcases hsub with hj0 | hj1'
            · simp [hj0]
            · exact (hj1 hj1').elim
          · have hsub := hy1_sub j (by change G.Adj a.val b.val at hab; rw [← hj, hay] at hab; exact hab.symm)
            simp [hmod2] at hsub
            rcases hsub with hj1' | hj2
            · exact (hj1 hj1').elim
            · simp [hj2]
        · have ha_eq : a.val = y0 ∨ a.val = y1 := by
            rcases hS_cases a with h | h | ⟨h, _⟩
            · exact Or.inl h
            · exact Or.inr h
            · exact (ha h).elim
          have hb_eq : b.val = y0 ∨ b.val = y1 := by
            rcases hS_cases b with h | h | ⟨h, _⟩
            · exact Or.inl h
            · exact Or.inr h
            · exact (hb h).elim
          change G.Adj a.val b.val at hab
          rcases ha_eq with hay | hay <;> rcases hb_eq with hby | hby <;> rw [hay, hby] at hab
          · exact (hab.ne rfl).elim
          · exact (hnot hab).elim
          · exact (hnot hab.symm).elim
          · exact (hab.ne rfl).elim
      have hle := hB_max S hS_conn hS_bip
      omega
    -- Now `G.Adj y0 y1`, so `(v 0, y0, y1, v 2, v 3, ..., v (m-1))` is an induced odd cycle `C_{m+1}`!
    right
    let L := m + 1
    let c : Fin L → α := fun i =>
      if h0 : i.val = 0 then v ⟨0, by omega⟩
      else if h1 : i.val = 1 then y0
      else if h2 : i.val = 2 then y1
      else v ⟨i.val - 1, by omega⟩
    refine ⟨L, c, ⟨by omega, by omega, ?_, ?_⟩, by omega, fun S h1 h2 => by have := hB_max S h1 h2; omega⟩
    · intro i j hij
      dsimp only [c] at hij
      split_ifs at hij with hi0 hj0 hj1 hj2 hi1 hj0' hj1' hj2' hi2 hj0'' hj1'' hj2'' hj0''' hj1''' hj2'''
      all_goals try exact Fin.ext (by omega)
      all_goals try exact (hy0B (hij ▸ hv_mem _)).elim
      all_goals try exact (hy0B (hij.symm ▸ hv_mem _)).elim
      all_goals try exact (hy1B (hij ▸ hv_mem _)).elim
      all_goals try exact (hy1B (hij.symm ▸ hv_mem _)).elim
      all_goals try exact (hy0_ne_y1 hij).elim
      all_goals try exact (hy0_ne_y1 hij.symm).elim
      all_goals (have := congrArg Fin.val (hv_inj hij); dsimp at this; exact Fin.ext (by omega))
    · intro i j
      dsimp only [c]
      split_ifs with hi0 hj0 hj1 hj2 hi1 hj0' hj1' hj2' hi2 hj0'' hj1'' hj2'' hj0''' hj1''' hj2'''
      -- (0, 0)
      · exact ⟨fun h => (h.ne rfl).elim, fun h => by rcases h with h | h <;> (rw [hi0, hj0] at h; simp [Nat.mod_eq_of_lt (show 1 < L by omega)] at h)⟩
      -- (0, 1)
      · exact ⟨fun _ => Or.inl (by rw [hi0, hj1, Nat.mod_eq_of_lt (by omega)]), fun _ => hy0_0⟩
      -- (0, 2)
      · constructor
        · intro hadj; have := hy1_sub ⟨0, by omega⟩ hadj; simp [hmod2] at this
        · rintro (h | h) <;> (rw [hi0, hj2] at h; simp [Nat.mod_eq_of_lt (show 1 < L by omega), Nat.mod_eq_of_lt (show 3 < L by omega)] at h)
      -- (0, ≥3)
      · rw [hv_adj]; dsimp only
        constructor
        · rintro (h | h)
          · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
          · by_cases hjm : j.val - 1 + 1 < m
            · rw [Nat.mod_eq_of_lt hjm] at h; omega
            · have : j.val = m := by omega
              right; rw [hi0, this, show m + 1 = L by rfl, Nat.mod_self]
        · rintro (h | h)
          · rw [hi0, Nat.mod_eq_of_lt (by omega)] at h; omega
          · by_cases hjm : j.val + 1 < L
            · rw [Nat.mod_eq_of_lt hjm, hi0] at h; omega
            · have : j.val = m := by omega
              right; rw [this, show m - 1 + 1 = m by omega, Nat.mod_self]
      -- (1, 0)
      · exact ⟨fun _ => Or.inr (by rw [hi1, hj0', Nat.mod_eq_of_lt (by omega)]), fun _ => hy0_0.symm⟩
      -- (1, 1)
      · exact ⟨fun h => (h.ne rfl).elim, fun h => by rcases h with h | h <;> (rw [hi1, hj1', Nat.mod_eq_of_lt (by omega)] at h; omega)⟩
      -- (1, 2)
      · exact ⟨fun _ => Or.inl (by rw [hi1, hj2', Nat.mod_eq_of_lt (by omega)]), fun _ => hy01_adj⟩
      -- (1, ≥3)
      · constructor
        · intro hadj; have := hy0_sub ⟨j.val - 1, by omega⟩ hadj.symm; simp [hmod1] at this; omega
        · rintro (h | h)
          · rw [hi1, Nat.mod_eq_of_lt (by omega)] at h; omega
          · by_cases hjm : j.val + 1 < L
            · rw [Nat.mod_eq_of_lt hjm, hi1] at h; omega
            · rw [show j.val + 1 = L by omega, Nat.mod_self, hi1] at h; omega
      -- (2, 0)
      · constructor
        · intro hadj; have := hy1_sub ⟨0, by omega⟩ hadj.symm; simp [hmod2] at this
        · rintro (h | h) <;> (rw [hi2, hj0''] at h; simp [Nat.mod_eq_of_lt (show 1 < L by omega), Nat.mod_eq_of_lt (show 3 < L by omega)] at h)
      -- (2, 1)
      · exact ⟨fun _ => Or.inr (by rw [hi2, hj1'', Nat.mod_eq_of_lt (by omega)]), fun _ => hy01_adj.symm⟩
      -- (2, 2)
      · exact ⟨fun h => (h.ne rfl).elim, fun h => by rcases h with h | h <;> (rw [hi2, hj2'', Nat.mod_eq_of_lt (by omega)] at h; omega)⟩
      -- (2, ≥3)
      · constructor
        · intro hadj
          have hsub := hy1_sub ⟨j.val - 1, by omega⟩ hadj.symm
          simp [hmod2] at hsub
          have hj3 : j.val = 3 := by omega
          left; rw [hi2, hj3, Nat.mod_eq_of_lt (by omega)]
        · rintro (h | h)
          · rw [hi2, Nat.mod_eq_of_lt (by omega)] at h
            have : (⟨j.val - 1, by omega⟩ : Fin m) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this]; exact hy1_2'.symm
          · by_cases hjm : j.val + 1 < L
            · rw [Nat.mod_eq_of_lt hjm, hi2] at h; omega
            · rw [show j.val + 1 = L by omega, Nat.mod_self, hi2] at h; omega
      -- (≥3, 0)
      · rw [hv_adj]; dsimp only
        constructor
        · rintro (h | h)
          · by_cases him : i.val - 1 + 1 < m
            · rw [Nat.mod_eq_of_lt him] at h; omega
            · have : i.val = m := by omega
              left; rw [hj0''', this, show m + 1 = L by rfl, Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
        · rintro (h | h)
          · by_cases him : i.val + 1 < L
            · rw [Nat.mod_eq_of_lt him, hj0'''] at h; omega
            · have : i.val = m := by omega
              left; rw [this, show m - 1 + 1 = m by omega, Nat.mod_self]
          · rw [hj0''', Nat.mod_eq_of_lt (by omega)] at h; omega
      -- (≥3, 1)
      · constructor
        · intro hadj; have := hy0_sub ⟨i.val - 1, by omega⟩ hadj; simp [hmod1] at this; omega
        · rintro (h | h)
          · by_cases him : i.val + 1 < L
            · rw [Nat.mod_eq_of_lt him, hj1'''] at h; omega
            · rw [show i.val + 1 = L by omega, Nat.mod_self, hj1'''] at h; omega
          · rw [hj1''', Nat.mod_eq_of_lt (by omega)] at h; omega
      -- (≥3, 2)
      · constructor
        · intro hadj
          have hsub := hy1_sub ⟨i.val - 1, by omega⟩ hadj
          simp [hmod2] at hsub
          have hi3 : i.val = 3 := by omega
          right; rw [hi3, hj2''', Nat.mod_eq_of_lt (by omega)]
        · rintro (h | h)
          · by_cases him : i.val + 1 < L
            · rw [Nat.mod_eq_of_lt him, hj2'''] at h; omega
            · rw [show i.val + 1 = L by omega, Nat.mod_self, hj2'''] at h; omega
          · rw [hj2''', Nat.mod_eq_of_lt (by omega)] at h
            have : (⟨i.val - 1, by omega⟩ : Fin m) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this]; exact hy1_2'
      -- (≥3, ≥3)
      · rw [hv_adj]; dsimp only
        constructor
        · rintro (h | h)
          · by_cases him : i.val - 1 + 1 < m
            · rw [Nat.mod_eq_of_lt him] at h
              left; rw [Nat.mod_eq_of_lt (by omega)]; omega
            · rw [show i.val - 1 + 1 = m by omega, Nat.mod_self] at h; omega
          · by_cases hjm : j.val - 1 + 1 < m
            · rw [Nat.mod_eq_of_lt hjm] at h
              right; rw [Nat.mod_eq_of_lt (by omega)]; omega
            · rw [show j.val - 1 + 1 = m by omega, Nat.mod_self] at h; omega
        · rintro (h | h)
          · by_cases him : i.val + 1 < L
            · rw [Nat.mod_eq_of_lt him] at h
              left; rw [Nat.mod_eq_of_lt (by omega)]; omega
            · rw [show i.val + 1 = L by omega, Nat.mod_self] at h; omega
          · by_cases hjm : j.val + 1 < L
            · rw [Nat.mod_eq_of_lt hjm] at h
              right; rw [Nat.mod_eq_of_lt (by omega)]; omega
            · rw [show j.val + 1 = L by omega, Nat.mod_self] at h; omega

end InducedOddCycleReduction

section ResidualThreeAndMain

open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Cyclic adjacency on `Fin L`. -/
private def cycAdj (L : ℕ) (i j : Fin L) : Prop :=
  (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val

/-- Rotation of an induced cycle `c : Fin L → α` by `s : ℕ`. -/
private def rotCycle {L : ℕ} (hL : 0 < L) (c : Fin L → α) (s : ℕ) : Fin L → α :=
  fun i => c ⟨(i.val + s) % L, Nat.mod_lt _ hL⟩

omit [Fintype α] [DecidableEq α] in
private lemma hasInducedOddCycle_rot (G : SimpleGraph α) {L : ℕ} {c : Fin L → α}
    (hc : HasInducedOddCycle G L c) (s : ℕ) :
    HasInducedOddCycle G L (rotCycle (by have := hc.1; omega) c s) := by
  obtain ⟨hL5, hLodd, hcinj, hcadj⟩ := hc
  have hLpos : 0 < L := by omega
  refine ⟨hL5, hLodd, ?_, ?_⟩
  · intro i j hij
    have h1 := congrArg Fin.val (hcinj hij)
    dsimp [rotCycle] at h1
    have hmod : i.val % L = j.val % L := by
      have := Nat.ModEq.add_right_cancel' s (show i.val + s ≡ j.val + s [MOD L] from h1)
      exact this
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
    exact Fin.ext hmod
  · intro i j
    dsimp [rotCycle]
    rw [hcadj]
    dsimp only
    constructor
    · rintro (h | h)
      · left
        rw [Nat.mod_add_mod] at h
        have h2 : (i.val + 1 + s) % L = (j.val + s) % L := by
          simpa [show i.val + s + 1 = i.val + 1 + s by omega] using h
        have h3 := Nat.ModEq.add_right_cancel' s (show (i.val + 1) + s ≡ j.val + s [MOD L] from h2)
        simpa [Nat.ModEq, Nat.mod_eq_of_lt j.isLt] using h3
      · right
        rw [Nat.mod_add_mod] at h
        have h2 : (j.val + 1 + s) % L = (i.val + s) % L := by
          simpa [show j.val + s + 1 = j.val + 1 + s by omega] using h
        have h3 := Nat.ModEq.add_right_cancel' s (show (j.val + 1) + s ≡ i.val + s [MOD L] from h2)
        simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt] using h3
    · rintro (h | h)
      · left
        rw [Nat.mod_add_mod, show i.val + s + 1 = (i.val + 1) + s by omega,
            ← Nat.mod_add_mod (i.val + 1) L s, h]
      · right
        rw [Nat.mod_add_mod, show j.val + s + 1 = (j.val + 1) + s by omega,
            ← Nat.mod_add_mod (j.val + 1) L s, h]

omit [Fintype α] [DecidableEq α] in
/-- Helper: if `∀ v, G.dist u v ≤ 2`, then `G.radius.toNat ≠ 3`. -/
private lemma radius_ne_three_of_dist_le_two [Nontrivial α] (G : SimpleGraph α)
    (hG : G.Connected) (u : α) (h2 : ∀ v : α, G.dist u v ≤ 2) :
    G.radius.toNat ≠ 3 := by
  intro hr3
  have htop : G.radius ≠ ⊤ := fun h => by rw [h] at hr3; simp at hr3
  have hrad_eq : G.radius = (3 : ENat) := by
    have := ENat.natCast_toNat htop
    rw [hr3] at this; exact this.symm
  have hle : G.radius ≤ G.eccent u := iInf_le G.eccent u
  have hecc : G.eccent u ≤ (2 : ENat) := by
    unfold SimpleGraph.eccent
    refine iSup_le fun v => ?_
    obtain ⟨q, hq⟩ := (hG u v).exists_walk_length_eq_dist
    calc G.edist u v ≤ (q.length : ENat) := G.edist_le q
      _ = (G.dist u v : ENat) := by exact_mod_cast hq
      _ ≤ (2 : ENat) := by exact_mod_cast h2 v
  have : (3 : ENat) ≤ 2 := by rw [← hrad_eq]; exact hle.trans hecc
  exact absurd this (by decide)

omit [Fintype α] [DecidableEq α] in
/-- Helper: `dist` along an induced cycle `c : Fin L → α` from `c i` to `c j` is `≤` step count. -/
private lemma dist_cycle_step_le (G : SimpleGraph α) (hG : G.Connected) {L : ℕ} {c : Fin L → α}
    (hc : HasInducedOddCycle G L c) (a : ℕ) (k : ℕ) :
    G.dist (c ⟨a % L, Nat.mod_lt _ (by have := hc.1; omega)⟩)
      (c ⟨(a + k) % L, Nat.mod_lt _ (by have := hc.1; omega)⟩) ≤ k := by
  have hL : 0 < L := by have := hc.1; omega
  induction k with
  | zero => simp
  | succ t ih =>
    have hadj : G.Adj (c ⟨(a + t) % L, Nat.mod_lt _ hL⟩)
        (c ⟨(a + (t + 1)) % L, Nat.mod_lt _ hL⟩) := by
      rw [hc.2.2.2]; left; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
    have htri := SimpleGraph.Connected.dist_triangle hG
      (u := c ⟨a % L, Nat.mod_lt _ hL⟩)
      (v := c ⟨(a + t) % L, Nat.mod_lt _ hL⟩)
      (w := c ⟨(a + (t + 1)) % L, Nat.mod_lt _ hL⟩)
    have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    omega

/-- Helper: basic properties of `N(z) ∩ C_L` for `z ∉ C_L` when `G` is connected, claw-free,
and every connected induced bipartite subgraph has cardinality `≤ L - 1`. -/
private lemma cycle_nb_basic (G : SimpleGraph α) (hG : G.Connected) (hcf : IsClawFree G)
    {L : ℕ} {c : Fin L → α} (hc : HasInducedOddCycle G L c)
    (hmax : ∀ S : Finset α, (G.induce (S : Set α)).Connected →
      (G.induce (S : Set α)).IsBipartite → S.card ≤ L - 1) :
    let C : Finset α := Finset.univ.image c
    (∀ z : α, z ∉ C → ∃ i : Fin L, G.Adj (c i) z) ∧
    (∀ z : α, z ∉ C → 3 ≤ (Finset.univ.filter fun i : Fin L => G.Adj (c i) z).card) ∧
    (∀ z : α, z ∉ C → ∀ i : Fin L, G.Adj (c i) z →
      G.Adj (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by have := hc.1; omega)⟩) z ∨
      G.Adj (c ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by have := hc.1; omega)⟩) z) := by
  classical
  obtain ⟨hL5, hLodd, hcinj, hcadj⟩ := hc
  have hLpos : 0 < L := by omega
  let C : Finset α := Finset.univ.image c
  have hC_card : C.card = L := by
    rw [Finset.card_image_of_injective _ hcinj, Finset.card_univ, Fintype.card_fin]
  -- Part 1: If `z ∉ C` has at least 1 neighbor on `C`, it has at least 3 neighbors on `C`.
  have hge3 : ∀ z : α, z ∉ C → (∃ i : Fin L, G.Adj (c i) z) →
      3 ≤ (Finset.univ.filter fun i : Fin L => G.Adj (c i) z).card := by
    intro z hzC ⟨i0, hi0⟩
    by_contra hlt
    let Nz : Finset (Fin L) := Finset.univ.filter fun i : Fin L => G.Adj (c i) z
    have hi0_mem : i0 ∈ Nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩
    -- Pick `j0 ≠ i0` such that `Nz ⊆ {i0, j0}`.
    have hex_j : ∃ j0 : Fin L, j0 ≠ i0 ∧ ∀ k ∈ Nz, k = i0 ∨ k = j0 := by
      by_cases h1 : Nz.card = 1
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
        have hxi0 : x = i0 := by
          have : i0 ∈ ({x} : Finset (Fin L)) := hx ▸ hi0_mem
          exact (Finset.mem_singleton.mp this).symm
        let j0 : Fin L := ⟨(i0.val + 1) % L, Nat.mod_lt _ hLpos⟩
        have hne : j0 ≠ i0 := by
          intro h; have := congrArg Fin.val h; dsimp [j0] at this
          by_cases hlt' : i0.val + 1 < L
          · rw [Nat.mod_eq_of_lt hlt'] at this; omega
          · rw [show i0.val + 1 = L by omega, Nat.mod_self] at this; omega
        refine ⟨j0, hne, fun k hk => Or.inl ?_⟩
        rw [hx, hxi0] at hk; exact Finset.mem_singleton.mp hk
      · have h2 : Nz.card = 2 := by
          have h1' : 1 ≤ Nz.card := Finset.card_pos.mpr ⟨i0, hi0_mem⟩
          have hlt' : Nz.card < 3 := by dsimp [Nz]; omega
          omega
        have her : (Nz.erase i0).card = 1 := by rw [Finset.card_erase_of_mem hi0_mem]; omega
        obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp her
        have hj0_mem : j0 ∈ Nz.erase i0 := by rw [hj0]; simp
        refine ⟨j0, (Finset.mem_erase.mp hj0_mem).1, fun k hk => ?_⟩
        by_cases hki : k = i0
        · exact Or.inl hki
        · right
          have : k ∈ Nz.erase i0 := Finset.mem_erase.mpr ⟨hki, hk⟩
          rw [hj0] at this; exact Finset.mem_singleton.mp this
    obtain ⟨j0, hj0_ne, hNz_sub⟩ := hex_j
    -- Build `S := insert z (C.erase (c j0))`: size `L`, connected, bipartite!
    let S : Finset α := insert z (C.erase (c j0))
    have hc_mem_C : ∀ k : Fin L, c k ∈ C := fun k => Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    have hS_card : S.card = L := by
      have hz_not : z ∉ C.erase (c j0) := fun h => hzC (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hz_not, Finset.card_erase_of_mem (hc_mem_C j0), hC_card]
      omega
    -- `C \ {c j0}` is the path `c (j0+1), c (j0+2), ..., c (j0+L-1)` (mod `L`).
    have hmem_S : ∀ t : ℕ, 1 ≤ t → t < L → c ⟨(j0.val + t) % L, Nat.mod_lt _ hLpos⟩ ∈ S := by
      intro t ht1 htL
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => ?_, hc_mem_C _⟩)
      have h1 := congrArg Fin.val (hcinj h); dsimp at h1
      have hsub := Nat.ModEq.add_left_cancel' j0.val
        (show j0.val + t ≡ j0.val + 0 [MOD L] from by simpa [Nat.ModEq, Nat.mod_eq_of_lt j0.isLt] using h1)
      simp only [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt htL] at hsub
      omega
    have hS_conn : (G.induce (S : Set α)).Connected := by
      have : Nonempty (S : Set α) := ⟨⟨z, Finset.mem_insert_self _ _⟩⟩
      have hchain : ∀ t : ℕ, (ht1 : 1 ≤ t) → (htL : t < L) →
          (G.induce (S : Set α)).Reachable
            ⟨c ⟨(j0.val + 1) % L, Nat.mod_lt _ hLpos⟩, hmem_S 1 (by omega) (by omega)⟩
            ⟨c ⟨(j0.val + t) % L, Nat.mod_lt _ hLpos⟩, hmem_S t ht1 htL⟩ := by
        intro t
        induction t with
        | zero => intro h; omega
        | succ r ih =>
          intro _ hrL
          by_cases hr0 : r = 0
          · subst hr0; exact Reachable.refl _
          · have hadj : (G.induce (S : Set α)).Adj
                ⟨c ⟨(j0.val + r) % L, Nat.mod_lt _ hLpos⟩, hmem_S r (by omega) (by omega)⟩
                ⟨c ⟨(j0.val + (r + 1)) % L, Nat.mod_lt _ hLpos⟩, hmem_S (r + 1) (by omega) hrL⟩ := by
              change G.Adj (c _) (c _)
              rw [hcadj]; left; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
            exact (ih (by omega) (by omega)).trans hadj.reachable
      have hto1 : ∀ k : Fin L, (hk : k ≠ j0) →
          (G.induce (S : Set α)).Reachable
            ⟨c ⟨(j0.val + 1) % L, Nat.mod_lt _ hLpos⟩, hmem_S 1 (by omega) (by omega)⟩
            ⟨c k, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hk (hcinj h), hc_mem_C k⟩)⟩ := by
        intro k hk
        let t := (k.val + L - j0.val) % L
        have htL : t < L := Nat.mod_lt _ hLpos
        have hjt : (j0.val + t) % L = k.val := by
          dsimp [t]
          rw [Nat.add_mod_mod, show j0.val + (k.val + L - j0.val) = k.val + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        have ht1 : 1 ≤ t := by
          by_contra h0
          have ht0 : t = 0 := by omega
          rw [ht0, Nat.add_zero, Nat.mod_eq_of_lt j0.isLt] at hjt
          exact hk (Fin.ext hjt.symm)
        have hreq := hchain t ht1 htL
        have heq : (⟨c ⟨(j0.val + t) % L, Nat.mod_lt _ hLpos⟩, hmem_S t ht1 htL⟩ : (S : Set α)) =
            ⟨c k, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hk (hcinj h), hc_mem_C k⟩)⟩ :=
          Subtype.ext (congrArg c (Fin.ext hjt))
        exact heq ▸ hreq
      have hto_all : ∀ x : (S : Set α),
          (G.induce (S : Set α)).Reachable
            ⟨c ⟨(j0.val + 1) % L, Nat.mod_lt _ hLpos⟩, hmem_S 1 (by omega) (by omega)⟩ x := by
        intro x
        have hx : x.val = z ∨ (x.val ∈ C ∧ x.val ≠ c j0) := by simpa [S] using x.property
        rcases hx with hxz | ⟨hxC, hxne⟩
        · have ri0 := hto1 i0 hj0_ne.symm
          have hadj : (G.induce (S : Set α)).Adj
              ⟨c i0, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hj0_ne (hcinj h).symm, hc_mem_C i0⟩)⟩
              x := by change G.Adj (c i0) x.val; rw [hxz]; exact hi0
          exact ri0.trans hadj.reachable
        · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hxC
          have hkne : k ≠ j0 := fun h => hxne (by rw [← hk, h])
          have rk := hto1 k hkne
          exact (show x = ⟨c k, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hkne (hcinj h), hc_mem_C k⟩)⟩ from
            Subtype.ext hk.symm) ▸ rk
      exact ⟨fun a b => (hto_all a).symm.trans (hto_all b)⟩
    have hS_bip : (G.induce (S : Set α)).IsBipartite := by
      -- Color `c k` by `((k.val + L - j0.val) % L) % 2` and `z` by opposite of `c i0`.
      let t_of : Fin L → ℕ := fun k => (k.val + L - j0.val) % L
      let col_c : Fin L → Fin 2 := fun k => if t_of k % 2 = 0 then 0 else 1
      let col_fn : ↑(S : Set α) → Fin 2 := fun x =>
        if h : x.val ∈ C then col_c (Finset.mem_image.mp h).choose
        else col_c i0 + 1
      have hcol_c_eq : ∀ k : Fin L, ∀ hx : c k ∈ S,
          col_fn ⟨c k, hx⟩ = col_c k := by
        intro k hx
        simp only [col_fn, hc_mem_C k, ↓reduceDIte]
        congr 1
        exact hcinj (Finset.mem_image.mp (hc_mem_C k)).choose_spec.2
      have hcol_z : ∀ hx : z ∈ S, col_fn ⟨z, hx⟩ = col_c i0 + 1 := fun hx => by
        simp [col_fn, hzC]
      refine ⟨Coloring.mk col_fn ?_⟩
      intro a b hab
      have haS : a.val = z ∨ (a.val ∈ C ∧ a.val ≠ c j0) := by simpa [S] using a.property
      have hbS : b.val = z ∨ (b.val ∈ C ∧ b.val ≠ c j0) := by simpa [S] using b.property
      change G.Adj a.val b.val at hab
      rcases haS with haz | ⟨haC, hane⟩ <;> rcases hbS with hbz | ⟨hbC, hbne⟩
      · exact (hab.ne (haz.trans hbz.symm)).elim
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hbC
        have hkne : k ≠ j0 := fun h => hbne (by rw [← hk, h])
        have hk_nb : k ∈ Nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk, ← haz]; exact hab.symm⟩
        have hki0 : k = i0 := (hNz_sub k hk_nb).resolve_right hkne
        have haeq : a = ⟨z, by rw [← haz]; exact a.property⟩ := Subtype.ext haz
        have hbeq : b = ⟨c k, by rw [hk]; exact b.property⟩ := Subtype.ext hk.symm
        rw [haeq, hbeq, hcol_z, hcol_c_eq, hki0]
        generalize col_c i0 = q; fin_cases q <;> decide
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp haC
        have hkne : k ≠ j0 := fun h => hane (by rw [← hk, h])
        have hk_nb : k ∈ Nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk, ← hbz]; exact hab⟩
        have hki0 : k = i0 := (hNz_sub k hk_nb).resolve_right hkne
        have haeq : a = ⟨c k, by rw [hk]; exact a.property⟩ := Subtype.ext hk.symm
        have hbeq : b = ⟨z, by rw [← hbz]; exact b.property⟩ := Subtype.ext hbz
        rw [haeq, hbeq, hcol_c_eq, hcol_z, hki0]
        generalize col_c i0 = q; fin_cases q <;> decide
      · obtain ⟨ka, _, hka⟩ := Finset.mem_image.mp haC
        obtain ⟨kb, _, hkb⟩ := Finset.mem_image.mp hbC
        have hka_ne : ka ≠ j0 := fun h => hane (by rw [← hka, h])
        have hkb_ne : kb ≠ j0 := fun h => hbne (by rw [← hkb, h])
        have haeq : a = ⟨c ka, by rw [hka]; exact a.property⟩ := Subtype.ext hka.symm
        have hbeq : b = ⟨c kb, by rw [hkb]; exact b.property⟩ := Subtype.ext hkb.symm
        rw [haeq, hbeq, hcol_c_eq, hcol_c_eq]
        rw [← hka, ← hkb, hcadj] at hab
        have hta_pos : 1 ≤ t_of ka := by
          by_contra h0; have h0' : t_of ka = 0 := by omega
          have : (j0.val + t_of ka) % L = ka.val := by
            dsimp [t_of]; rw [Nat.add_mod_mod, show j0.val + (ka.val + L - j0.val) = ka.val + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt ka.isLt]
          rw [h0', Nat.add_zero, Nat.mod_eq_of_lt j0.isLt] at this
          exact hka_ne (Fin.ext this.symm)
        have htb_pos : 1 ≤ t_of kb := by
          by_contra h0; have h0' : t_of kb = 0 := by omega
          have : (j0.val + t_of kb) % L = kb.val := by
            dsimp [t_of]; rw [Nat.add_mod_mod, show j0.val + (kb.val + L - j0.val) = kb.val + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt kb.isLt]
          rw [h0', Nat.add_zero, Nat.mod_eq_of_lt j0.isLt] at this
          exact hkb_ne (Fin.ext this.symm)
        have hta_lt : t_of ka < L := Nat.mod_lt _ hLpos
        have htb_lt : t_of kb < L := Nat.mod_lt _ hLpos
        have hstep_t : t_of ka + 1 = t_of kb ∨ t_of kb + 1 = t_of ka := by
          rcases hab with h | h
          · left
            have h1 : (t_of ka + 1) % L = t_of kb := by
              dsimp [t_of]
              rw [Nat.mod_add_mod, show ka.val + L - j0.val + 1 = (ka.val + 1) + L - j0.val by omega]
              have hm : (ka.val + 1) % L = kb.val % L := by rw [h, Nat.mod_eq_of_lt kb.isLt]
              have hm2 : (ka.val + 1 + (L - j0.val)) % L = (kb.val + (L - j0.val)) % L := by
                rw [Nat.add_mod, hm, ← Nat.add_mod]
              simpa [show ka.val + 1 + (L - j0.val) = ka.val + 1 + L - j0.val by omega,
                     show kb.val + (L - j0.val) = kb.val + L - j0.val by omega] using hm2
            by_cases hlt' : t_of ka + 1 < L
            · rwa [Nat.mod_eq_of_lt hlt'] at h1
            · rw [show t_of ka + 1 = L by omega, Nat.mod_self] at h1; omega
          · right
            have h1 : (t_of kb + 1) % L = t_of ka := by
              dsimp [t_of]
              have hm : (kb.val + 1) % L = ka.val % L := by rw [h, Nat.mod_eq_of_lt ka.isLt]
              have hm2 : (kb.val + 1 + (L - j0.val)) % L = (ka.val + (L - j0.val)) % L := by
                rw [Nat.add_mod, hm, ← Nat.add_mod]
              rw [Nat.mod_add_mod]
              simpa [show kb.val + L - j0.val + 1 = kb.val + 1 + (L - j0.val) by omega,
                     show ka.val + (L - j0.val) = ka.val + L - j0.val by omega] using hm2
            by_cases hlt' : t_of kb + 1 < L
            · rwa [Nat.mod_eq_of_lt hlt'] at h1
            · rw [show t_of kb + 1 = L by omega, Nat.mod_self] at h1; omega
        dsimp [col_c]
        rcases hstep_t with h | h <;> (by_cases hp : t_of ka % 2 = 0 <;> simp [hp, show t_of kb % 2 = 0 ↔ ¬ (t_of ka % 2 = 0) by omega])
    have hle := hmax S hS_conn hS_bip
    omega
  -- Part 2: Every `z ∉ C` has a neighbor in `C` (`V(G) = C ∪ N(C)`).
  have hnonempty : ∀ z : α, z ∉ C → ∃ i : Fin L, G.Adj (c i) z := by
    intro r hrC
    by_contra hno; push Not at hno
    -- Walk from `r` to `c ⟨0, hLpos⟩`; find first step into `N(C)`.
    obtain ⟨p⟩ := hG r (c ⟨0, hLpos⟩)
    -- By induction on walk `p : G.Walk a b` where `a ∉ C`, `∀ i, ¬ G.Adj (c i) a`, and `b ∈ C`,
    -- find `r' ∉ C`, `∀ i, ¬ G.Adj (c i) r'`, `z ∉ C`, `G.Adj r' z`, `∃ i, G.Adj (c i) z`.
    have hex_edge : ∀ {a b : α} (q : G.Walk a b),
        a ∉ C → (∀ i : Fin L, ¬ G.Adj (c i) a) → b ∈ C →
        ∃ r' z : α, r' ∉ C ∧ (∀ i : Fin L, ¬ G.Adj (c i) r') ∧ z ∉ C ∧ G.Adj z r' ∧
          (∃ i : Fin L, G.Adj (c i) z) := by
      intro a b q
      induction q with
      | nil => intro ha _ hb; exact (ha hb).elim
      | @cons a₁ b₁ c₁ h1 q' ih =>
        intro haC ha_no hcC
        by_cases hbC : b₁ ∈ C
        · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hbC
          exact (ha_no i (by rw [hi]; exact h1.symm)).elim
        · by_cases hb_nb : ∃ i : Fin L, G.Adj (c i) b₁
          · exact ⟨a₁, b₁, haC, ha_no, hbC, h1.symm, hb_nb⟩
          · push Not at hb_nb
            exact ih hbC hb_nb hcC
    obtain ⟨r', z, hr'C, hr'_no, hzC, hzr', hz_nb⟩ :=
      hex_edge p hrC hno (Finset.mem_image.mpr ⟨⟨0, hLpos⟩, Finset.mem_univ _, rfl⟩)
    -- `|N(z) ∩ C| ≥ 3`, pick 3 distinct indices `i1, i2, i3` on `C_L`; since `L ≥ 5`, `C_L` is triangle-free!
    have h3 := hge3 z hzC hz_nb
    let Nz := Finset.univ.filter fun i : Fin L => G.Adj (c i) z
    have h3' : 3 ≤ Nz.card := h3
    obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (by omega : 0 < Nz.card)
    have her1 : 2 ≤ (Nz.erase i1).card := by rw [Finset.card_erase_of_mem hi1]; omega
    obtain ⟨i2, hi2, i3, hi3, h23⟩ := Finset.one_lt_card.mp (by omega : 1 < (Nz.erase i1).card)
    have h12 : i1 ≠ i2 := (Finset.mem_erase.mp hi2).1.symm
    have h13 : i1 ≠ i3 := (Finset.mem_erase.mp hi3).1.symm
    have hi1_adj : G.Adj z (c i1) := (Finset.mem_filter.mp hi1).2.symm
    have hi2_adj : G.Adj z (c i2) := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi2)).2.symm
    have hi3_adj : G.Adj z (c i3) := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi3)).2.symm
    -- At least one pair among `{i1, i2, i3}` is NOT adjacent in `G` (since `C_L` has no triangles for `L ≥ 5`).
    have hnot_tri : ¬ G.Adj (c i1) (c i2) ∨ ¬ G.Adj (c i1) (c i3) ∨ ¬ G.Adj (c i2) (c i3) := by
      by_contra hall; push Not at hall
      obtain ⟨e12, e13, e23⟩ := hall
      rw [hcadj] at e12 e13 e23
      -- Each of `e12, e13, e23` says `x + 1 ≡ y` or `y + 1 ≡ x (mod L)`.
      -- Check all 8 orientations: in each, either two of `i1, i2, i3` are equal or `3 ≡ 0 (mod L)`, impossible for `L ≥ 5`!
      have hne_val12 : i1.val ≠ i2.val := fun h => h12 (Fin.ext h)
      have hne_val13 : i1.val ≠ i3.val := fun h => h13 (Fin.ext h)
      have hne_val23 : i2.val ≠ i3.val := fun h => h23 (Fin.ext h)
      have hstep : ∀ x y : Fin L, (x.val + 1) % L = y.val →
          (x.val + 1 = y.val ∨ (x.val = L - 1 ∧ y.val = 0)) := by
        intro x y h
        by_cases hlt : x.val + 1 < L
        · left; rwa [Nat.mod_eq_of_lt hlt] at h
        · right; have hx : x.val = L - 1 := by omega
          rw [hx, show L - 1 + 1 = L by omega, Nat.mod_self] at h
          exact ⟨hx, h.symm⟩
      rcases e12 with h | h <;> rcases hstep _ _ h with h12' | ⟨h12a, h12b⟩ <;>
      rcases e13 with h' | h' <;> rcases hstep _ _ h' with h13' | ⟨h13a, h13b⟩ <;>
      rcases e23 with h'' | h'' <;> rcases hstep _ _ h'' with h23' | ⟨h23a, h23b⟩ <;>
      omega
    have hclaw : ∀ a b : Fin L, a ≠ b → G.Adj z (c a) → G.Adj z (c b) → ¬ G.Adj (c a) (c b) → False := by
      intro a b hab hza hzb hnab
      have hne_ar : c a ≠ r' := fun h => hr'C (h ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
      have hne_br : c b ≠ r' := fun h => hr'C (h ▸ Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
      rcases hcf z (c a) (c b) r' hza hzb hzr' (fun h => hab (hcinj h)) hne_ar hne_br with h | h | h
      · exact hnab h
      · exact hr'_no a h
      · exact hr'_no b h
    rcases hnot_tri with h | h | h
    · exact hclaw i1 i2 h12 hi1_adj hi2_adj h
    · exact hclaw i1 i3 h13 hi1_adj hi3_adj h
    · exact hclaw i2 i3 h23 hi2_adj hi3_adj h
  -- Part 3: Every `c i ∈ N(z) ∩ C` has `c (i+1)` or `c (i-1)` in `N(z) ∩ C`.
  have hno_iso : ∀ z : α, z ∉ C → ∀ i : Fin L, G.Adj (c i) z →
      G.Adj (c ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩) z ∨
      G.Adj (c ⟨(i.val + L - 1) % L, Nat.mod_lt _ hLpos⟩) z := by
    intro z hzC i hiz
    by_contra hboth; push Not at hboth
    let ip : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩
    let im : Fin L := ⟨(i.val + L - 1) % L, Nat.mod_lt _ hLpos⟩
    have hip : G.Adj (c i) (c ip) := (hcadj i ip).mpr (Or.inl rfl)
    have him : G.Adj (c i) (c im) := (hcadj i im).mpr (Or.inr (by
      dsimp [im]
      rw [Nat.mod_add_mod, show i.val + L - 1 + 1 = i.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]))
    have hnot_pm : ¬ G.Adj (c ip) (c im) := by
      rw [hcadj]; dsimp [ip, im]; push Not
      constructor
      · intro h
        rw [Nat.mod_add_mod] at h
        have hsub := Nat.ModEq.add_left_cancel' i.val
          (show i.val + 2 ≡ i.val + (L - 1) [MOD L] from by
            simpa [Nat.ModEq, show i.val + 1 + 1 = i.val + 2 by omega,
                   show i.val + (L - 1) = i.val + L - 1 by omega] using h)
        simp only [Nat.ModEq, Nat.mod_eq_of_lt (show 2 < L by omega),
                   Nat.mod_eq_of_lt (show L - 1 < L by omega)] at hsub
        omega
      · intro h
        rw [Nat.mod_add_mod, show i.val + L - 1 + 1 = i.val + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.isLt] at h
        have hsub := Nat.ModEq.add_left_cancel' i.val
          (show i.val + 0 ≡ i.val + 1 [MOD L] from by
            simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt] using h)
        simp only [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (show 1 < L by omega)] at hsub
        omega
    have hne_pm : c ip ≠ c im := by
      intro h; have h1 := congrArg Fin.val (hcinj h); dsimp [ip, im] at h1
      have hsub := Nat.ModEq.add_left_cancel' i.val
        (show i.val + 1 ≡ i.val + (L - 1) [MOD L] from by
          simpa [Nat.ModEq, show i.val + (L - 1) = i.val + L - 1 by omega] using h1)
      simp only [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < L by omega),
                 Nat.mod_eq_of_lt (show L - 1 < L by omega)] at hsub
      omega
    have hne_pz : c ip ≠ z := fun h => hzC (h ▸ Finset.mem_image.mpr ⟨ip, Finset.mem_univ _, rfl⟩)
    have hne_mz : c im ≠ z := fun h => hzC (h ▸ Finset.mem_image.mpr ⟨im, Finset.mem_univ _, rfl⟩)
    rcases hcf (c i) (c ip) (c im) z hip him hiz hne_pm hne_pz hne_mz with h | h | h
    · exact hnot_pm h
    · exact hboth.1 h
    · exact hboth.2 h
  exact ⟨hnonempty, fun z hzC => hge3 z hzC (hnonempty z hzC), hno_iso⟩

/-- `L = 5` is impossible when `rad(G) = 3` (since `ecc(c 0) ≤ 2`). -/
private lemma odd_cycle_len_ge_seven [Nontrivial α] (G : SimpleGraph α) (hG : G.Connected)
    (hcf : IsClawFree G) (hr3 : G.radius.toNat = 3)
    {L : ℕ} {c : Fin L → α} (hc : HasInducedOddCycle G L c)
    (hmax : ∀ S : Finset α, (G.induce (S : Set α)).Connected →
      (G.induce (S : Set α)).IsBipartite → S.card ≤ L - 1) :
    7 ≤ L := by
  classical
  have hL5 := hc.1
  have hLodd := hc.2.1
  by_contra hlt
  have hL_eq : L = 5 := by omega
  subst hL_eq
  obtain ⟨_, hge3, _⟩ := cycle_nb_basic G hG hcf hc hmax
  let C : Finset α := Finset.univ.image c
  -- Show `∀ v, G.dist (c 0) v ≤ 2`.
  have hdist2 : ∀ v : α, G.dist (c ⟨0, by omega⟩) v ≤ 2 := by
    intro v
    by_cases hvC : v ∈ C
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvC
      fin_cases i
      · simp
      · have h1 := dist_cycle_step_le G hG hc 0 1; dsimp at h1 ⊢; exact h1.trans (by omega)
      · have := dist_cycle_step_le G hG hc 0 2; simpa using this
      · have := dist_cycle_step_le G hG hc 3 2; rw [SimpleGraph.dist_comm]; simpa using this
      · have h1 := dist_cycle_step_le G hG hc 4 1; rw [SimpleGraph.dist_comm]; dsimp at h1 ⊢; exact h1.trans (by omega)
    · have h3 := hge3 v hvC
      let Nv : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 => G.Adj (c i) v
      let T : Finset (Fin 5) := {0, 1, 4}
      have hT3 : T.card = 3 := by decide
      have hinter : (Nv ∩ T).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hdisj : Disjoint Nv T := Finset.disjoint_iff_inter_eq_empty.mpr hempty
        have hun : (Nv ∪ T).card = Nv.card + T.card := Finset.card_union_of_disjoint hdisj
        have hle : (Nv ∪ T).card ≤ 5 := by
          have := Finset.card_le_univ (Nv ∪ T); simpa using this
        have h3' : 3 ≤ Nv.card := h3
        omega
      obtain ⟨i, hi⟩ := hinter
      have hiN : G.Adj (c i) v := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
      have hiT : i ∈ T := (Finset.mem_inter.mp hi).2
      have hdi : G.dist (c ⟨0, by omega⟩) (c i) ≤ 1 := by
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hiT
        rcases hiT with rfl | rfl | rfl
        · simp
        · have := dist_cycle_step_le G hG hc 0 1; simpa using this
        · have := dist_cycle_step_le G hG hc 4 1; rw [SimpleGraph.dist_comm]; simpa using this
      have htri := SimpleGraph.Connected.dist_triangle hG (u := c ⟨0, by omega⟩) (v := c i) (w := v)
      have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr hiN
      omega
  exact radius_ne_three_of_dist_le_two G hG (c ⟨0, by omega⟩) hdist2 hr3

/-- Classification of `N(z) ∩ C_L` for `z ∉ C_L` when `7 ≤ L` (`L` odd). -/
private lemma cycle_nb_classify (G : SimpleGraph α) (hG : G.Connected) (hcf : IsClawFree G)
    {L : ℕ} {c : Fin L → α} (hc : HasInducedOddCycle G L c) (hL7 : 7 ≤ L)
    (hmax : ∀ S : Finset α, (G.induce (S : Set α)).Connected →
      (G.induce (S : Set α)).IsBipartite → S.card ≤ L - 1)
    (z : α) (hzC : z ∉ Finset.univ.image c) :
    (∃ s : ℕ, ∀ i : Fin L, G.Adj (c i) z ↔
      i.val = s % L ∨ i.val = (s + 1) % L ∨ i.val = (s + 2) % L) ∨
    (∃ s : ℕ, ∀ i : Fin L, G.Adj (c i) z ↔
      i.val = s % L ∨ i.val = (s + 1) % L ∨ i.val = (s + 2) % L ∨ i.val = (s + 3) % L) ∨
    (∃ s j : ℕ, 3 ≤ j ∧ j ≤ L - 3 ∧ ∀ i : Fin L, G.Adj (c i) z ↔
      i.val = s % L ∨ i.val = (s + 1) % L ∨ i.val = (s + j) % L ∨ i.val = (s + j + 1) % L) := by
  classical
  have hLpos : 0 < L := by omega
  obtain ⟨hne, hge3, hno_iso⟩ := cycle_nb_basic G hG hcf hc hmax
  -- Helper: `z` cannot be adjacent to 3 pairwise non-adjacent vertices of `C_L`.
  have hno_ind3 : ∀ a b d : Fin L, a ≠ b → a ≠ d → b ≠ d →
      ¬ G.Adj (c a) (c b) → ¬ G.Adj (c a) (c d) → ¬ G.Adj (c b) (c d) →
      G.Adj (c a) z → G.Adj (c b) z → G.Adj (c d) z → False := by
    intro a b d hab had hbd nab nad nbd ha hb hd
    rcases hcf z (c a) (c b) (c d) ha.symm hb.symm hd.symm
        (fun h => hab (hc.2.2.1 h)) (fun h => had (hc.2.2.1 h)) (fun h => hbd (hc.2.2.1 h)) with
      h | h | h
    · exact nab h
    · exact nad h
    · exact nbd h
  -- Helper: non-adjacency on `C_L` when `2 ≤ k ≤ L - 2` apart.
  have hnonadj : ∀ x y : Fin L,
      (x.val + 1) % L ≠ y.val → (y.val + 1) % L ≠ x.val → ¬ G.Adj (c x) (c y) := by
    intro x y h1 h2; rw [hc.2.2.2]; push Not; exact ⟨h1, h2⟩
  -- First, `∃ a : Fin L, ¬ G.Adj (c a) z` (else `{0, 2, 4}` is an independent 3-set in `N(z) ∩ C_L`).
  have hex_non : ∃ a : Fin L, ¬ G.Adj (c a) z := by
    by_contra hall; push Not at hall
    exact hno_ind3 ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (hnonadj _ _ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                   (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))
      (hnonadj _ _ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                   (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))
      (hnonadj _ _ (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
                   (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))
      (hall _) (hall _) (hall _)
  -- Find an arc-start `s < L` such that `¬ G.Adj (c ((s + L - 1) % L)) z` and `G.Adj (c s) z`.
  have hex_start : ∃ (s : ℕ) (hs : s < L),
      ¬ G.Adj (c ⟨(s + L - 1) % L, Nat.mod_lt _ hLpos⟩) z ∧
      G.Adj (c ⟨s, hs⟩) z := by
    obtain ⟨a, ha⟩ := hex_non
    obtain ⟨b, hb⟩ := hne z hzC
    -- Walk forward from `a` until we first hit a neighbor of `z`.
    let T : Finset ℕ := (Finset.range L).filter fun t => G.Adj (c ⟨(a.val + t) % L, Nat.mod_lt _ hLpos⟩) z
    have hT_ne : T.Nonempty := by
      let tb := (b.val + L - a.val) % L
      refine ⟨tb, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hLpos), ?_⟩⟩
      have heq : (a.val + tb) % L = b.val := by
        dsimp [tb]
        rw [Nat.add_mod_mod, show a.val + (b.val + L - a.val) = b.val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
      have : (⟨(a.val + tb) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = b := Fin.ext heq
      rwa [this]
    let t0 := T.min' hT_ne
    have ht0_mem : t0 ∈ T := Finset.min'_mem T hT_ne
    have ht0_lt : t0 < L := Finset.mem_range.mp (Finset.mem_filter.mp ht0_mem).1
    have ht0_adj : G.Adj (c ⟨(a.val + t0) % L, Nat.mod_lt _ hLpos⟩) z := (Finset.mem_filter.mp ht0_mem).2
    have ht0_pos : 1 ≤ t0 := by
      by_contra h0; have h0' : t0 = 0 := by omega
      have hfin : (⟨(a.val + t0) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = a :=
        Fin.ext (by dsimp; rw [h0', Nat.add_zero, Nat.mod_eq_of_lt a.isLt])
      rw [hfin] at ht0_adj
      exact ha ht0_adj
    have hprev_not : ¬ G.Adj (c ⟨(a.val + (t0 - 1)) % L, Nat.mod_lt _ hLpos⟩) z := by
      intro hadj
      have hmem : t0 - 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hadj⟩
      have := Finset.min'_le T (t0 - 1) hmem
      omega
    refine ⟨(a.val + t0) % L, Nat.mod_lt _ hLpos, ?_, ht0_adj⟩
    have heq : ((a.val + t0) % L + L - 1) % L = (a.val + (t0 - 1)) % L := by
      have h1 : (a.val + t0) % L + L - 1 = (a.val + t0) % L + (L - 1) := by omega
      rw [h1, Nat.mod_add_mod]
      have h2 : a.val + t0 + (L - 1) = a.val + (t0 - 1) + L := by omega
      rw [h2, Nat.add_mod_right]
    have : (⟨((a.val + t0) % L + L - 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) =
        ⟨(a.val + (t0 - 1)) % L, Nat.mod_lt _ hLpos⟩ := Fin.ext heq
    rwa [this]
  obtain ⟨s, hsL, hnot_prev, hs_adj⟩ := hex_start
  -- Rotate `c` by `s` so `0 ∈ N(z)` and `L - 1 ∉ N(z)`!
  let cr : Fin L → α := rotCycle hLpos c s
  have hcr : HasInducedOddCycle G L cr := hasInducedOddCycle_rot G hc s
  have hcr_set : Finset.univ.image cr = Finset.univ.image c := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨⟨(i.val + s) % L, Nat.mod_lt _ hLpos⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨⟨(i.val + L - s) % L, Nat.mod_lt _ hLpos⟩, ?_⟩
      dsimp [cr, rotCycle]; congr 1; apply Fin.ext; dsimp
      rw [Nat.mod_add_mod, show i.val + L - s + s = i.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hzCr : z ∉ Finset.univ.image cr := by rwa [hcr_set]
  obtain ⟨_, hge3_r, hno_iso_r⟩ := cycle_nb_basic G hG hcf hcr hmax
  have hr0 : G.Adj (cr ⟨0, by omega⟩) z := by
    dsimp [cr, rotCycle]; simpa [Nat.mod_eq_of_lt hsL] using hs_adj
  have hrL1 : ¬ G.Adj (cr ⟨L - 1, by omega⟩) z := by
    dsimp [cr, rotCycle]
    have : (L - 1 + s) % L = (s + L - 1) % L := by congr 1; omega
    simpa [this] using hnot_prev
  have hr1 : G.Adj (cr ⟨1, by omega⟩) z := by
    rcases hno_iso_r z hzCr ⟨0, by omega⟩ hr0 with h | h
    · simpa [Nat.mod_eq_of_lt (show 1 < L by omega)] using h
    · exact (hrL1 (by simpa [Nat.mod_eq_of_lt (show L - 1 < L by omega)] using h)).elim
  have hno_ind3_r : ∀ a b d : ℕ, (ha : a < L) → (hb : b < L) → (hd : d < L) →
      a + 2 ≤ b → b + 2 ≤ d → d ≤ L - 2 →
      G.Adj (cr ⟨a, ha⟩) z → G.Adj (cr ⟨b, hb⟩) z → G.Adj (cr ⟨d, hd⟩) z → False := by
    intro a b d ha hb hd hab hbd hdL fa fb fd
    have hnon : ∀ u v : ℕ, (hu : u < L) → (hv : v < L) → u + 2 ≤ v → v - u ≤ L - 2 →
        ¬ G.Adj (cr ⟨u, hu⟩) (cr ⟨v, hv⟩) := by
      intro u v hu hv huv1 huv2
      rw [hcr.2.2.2]; dsimp; push Not; constructor
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · by_cases hv1 : v + 1 < L
        · rw [Nat.mod_eq_of_lt hv1]; omega
        · rw [show v + 1 = L by omega, Nat.mod_self]; omega
    rcases hcf z (cr ⟨a, ha⟩) (cr ⟨b, hb⟩) (cr ⟨d, hd⟩) fa.symm fb.symm fd.symm
        (fun h => by have := congrArg Fin.val (hcr.2.2.1 h); dsimp at this; omega)
        (fun h => by have := congrArg Fin.val (hcr.2.2.1 h); dsimp at this; omega)
        (fun h => by have := congrArg Fin.val (hcr.2.2.1 h); dsimp at this; omega) with h | h | h
    · exact hnon a b ha hb hab (by omega) h
    · exact hnon a d ha hd (by omega) (by omega) h
    · exact hnon b d hb hd hbd (by omega) h
  -- Helper to translate a characterization on `cr` back to `c` with shift `s`.
  have hback : ∀ (k : Fin L), cr ⟨(k.val + L - s) % L, Nat.mod_lt _ hLpos⟩ = c k := fun k => by
    dsimp [cr, rotCycle]; congr 1; apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, show k.val + L - s + s = k.val + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  have hmod_iff : ∀ (i : Fin L) (t : ℕ), t < L →
      ((i.val + L - s) % L = t ↔ i.val = (s + t) % L) := by
    intro i t htL
    constructor
    · intro h
      have := congrArg (fun x => (x + s) % L) h
      rw [Nat.mod_add_mod, show i.val + L - s + s = i.val + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] at this
      simpa [Nat.add_comm] using this
    · intro h
      rw [h]
      have : ((s + t) % L + L - s) % L = t % L := by
        have h1 : (s + t) % L + L - s = (s + t) % L + (L - s) := by omega
        rw [h1, Nat.mod_add_mod, show s + t + (L - s) = t + L by omega, Nat.add_mod_right]
      rwa [Nat.mod_eq_of_lt htL] at this
  -- Now split on `G.Adj (cr ⟨2, _⟩) z`!
  by_cases hr2 : G.Adj (cr ⟨2, by omega⟩) z
  · -- No `k ∈ {4, ..., L - 2}` can be adjacent to `z` (else `{0, 2, k}` is ind3).
    have hno_ge4 : ∀ k : Fin L, 4 ≤ k.val → ¬ G.Adj (cr k) z := by
      intro k hk4 hkz
      by_cases hkL : k.val = L - 1
      · exact hrL1 ((show k = ⟨L - 1, by omega⟩ from Fin.ext hkL) ▸ hkz)
      · exact hno_ind3_r 0 2 k.val (by omega) (by omega) k.isLt (by omega) (by omega) (by omega) hr0 hr2 hkz
    by_cases hr3 : G.Adj (cr ⟨3, by omega⟩) z
    · -- Type 2: `{0, 1, 2, 3}`
      right; left; refine ⟨s, fun i => ?_⟩
      rw [← hback i]
      let r : Fin L := ⟨(i.val + L - s) % L, Nat.mod_lt _ hLpos⟩
      have hiff : G.Adj (cr r) z ↔ r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 := by
        constructor
        · intro hadj
          by_contra hnone; push Not at hnone
          exact hno_ge4 r (by omega) hadj
        · rintro (h | h | h | h)
          · exact (show r = ⟨0, by omega⟩ from Fin.ext h) ▸ hr0
          · exact (show r = ⟨1, by omega⟩ from Fin.ext h) ▸ hr1
          · exact (show r = ⟨2, by omega⟩ from Fin.ext h) ▸ hr2
          · exact (show r = ⟨3, by omega⟩ from Fin.ext h) ▸ hr3
      rw [hiff]
      simp only [r]
      rw [hmod_iff i 0 (by omega), hmod_iff i 1 (by omega),
          hmod_iff i 2 (by omega), hmod_iff i 3 (by omega), Nat.add_zero]
    · -- Type 1: `{0, 1, 2}`
      left; refine ⟨s, fun i => ?_⟩
      rw [← hback i]
      let r : Fin L := ⟨(i.val + L - s) % L, Nat.mod_lt _ hLpos⟩
      have hiff : G.Adj (cr r) z ↔ r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by
        constructor
        · intro hadj
          by_contra hnone; push Not at hnone
          by_cases h3 : r.val = 3
          · exact hr3 ((show r = ⟨3, by omega⟩ from Fin.ext h3) ▸ hadj)
          · exact hno_ge4 r (by omega) hadj
        · rintro (h | h | h)
          · exact (show r = ⟨0, by omega⟩ from Fin.ext h) ▸ hr0
          · exact (show r = ⟨1, by omega⟩ from Fin.ext h) ▸ hr1
          · exact (show r = ⟨2, by omega⟩ from Fin.ext h) ▸ hr2
      rw [hiff]
      simp only [r]
      rw [hmod_iff i 0 (by omega), hmod_iff i 1 (by omega),
          hmod_iff i 2 (by omega), Nat.add_zero]
  · -- `¬ G.Adj (cr 2) z`: since `|N(z) ∩ C_L| ≥ 3`, pick smallest `j ≥ 3` with `G.Adj (cr j) z`.
    -- Filter over `Fin L`
    let Jfin : Finset (Fin L) := Finset.univ.filter fun k : Fin L => 3 ≤ k.val ∧ G.Adj (cr k) z
    have hJ_ne : Jfin.Nonempty := by
      have h3 := hge3_r z hzCr
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : (Finset.univ.filter fun k : Fin L => G.Adj (cr k) z) ⊆
          ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin L)) := by
        intro k hk
        have hkz := (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot; push Not at hnot
        by_cases hk2 : k.val = 2
        · exact hr2 ((show k = ⟨2, by omega⟩ from Fin.ext hk2) ▸ hkz)
        · have hk3 : 3 ≤ k.val := by
            have h0 : k.val ≠ 0 := fun h => hnot.1 (Fin.ext h)
            have h1 : k.val ≠ 1 := fun h => hnot.2 (Fin.ext h)
            omega
          have : k ∈ Jfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk3, hkz⟩
          rw [hempty] at this; simp at this
      have hle := Finset.card_le_card hsub
      have hc2 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin L)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨jfin, hj_mem, hj_min⟩ := Jfin.exists_min_image Fin.val hJ_ne
    have hj3 : 3 ≤ jfin.val := (Finset.mem_filter.mp hj_mem).2.1
    have hj_adj : G.Adj (cr jfin) z := (Finset.mem_filter.mp hj_mem).2.2
    have hj_not_L1 : jfin.val ≠ L - 1 := fun h => hrL1 ((show jfin = ⟨L - 1, by omega⟩ from Fin.ext h) ▸ hj_adj)
    -- `jfin - 1` is NOT adjacent to `z` (if `jfin = 3`, it's `2`; if `jfin ≥ 4`, by minimality of `jfin`).
    have hj_prev_not : ¬ G.Adj (cr ⟨(jfin.val + L - 1) % L, Nat.mod_lt _ hLpos⟩) z := by
      have heq : (jfin.val + L - 1) % L = jfin.val - 1 := by
        rw [show jfin.val + L - 1 = (jfin.val - 1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      have hfin : (⟨(jfin.val + L - 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨jfin.val - 1, by omega⟩ :=
        Fin.ext heq
      rw [hfin]
      by_cases hj3' : jfin.val = 3
      · intro h; exact hr2 ((show (⟨jfin.val - 1, by omega⟩ : Fin L) = ⟨2, by omega⟩ from Fin.ext (by dsimp; omega)) ▸ h)
      · intro h
        have hmem : (⟨jfin.val - 1, by omega⟩ : Fin L) ∈ Jfin :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, h⟩
        have := hj_min _ hmem; dsimp at this; omega
    -- Hence `jfin + 1` IS adjacent to `z` (by `hno_iso_r`), so `jfin + 1 < L - 1` (i.e. `jfin ≤ L - 3`).
    have hj_next_adj : G.Adj (cr ⟨jfin.val + 1, by omega⟩) z := by
      rcases hno_iso_r z hzCr jfin hj_adj with h | h
      · have heq : (jfin.val + 1) % L = jfin.val + 1 := Nat.mod_eq_of_lt (by omega)
        exact (show (⟨(jfin.val + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨jfin.val + 1, by omega⟩ from Fin.ext heq) ▸ h
      · exact (hj_prev_not h).elim
    have hj_le : jfin.val ≤ L - 3 := by
      by_contra hgt
      have : jfin.val + 1 = L - 1 := by omega
      exact hrL1 ((show (⟨jfin.val + 1, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from Fin.ext this) ▸ hj_next_adj)
    -- No `k ≥ jfin + 2` can be adjacent to `z` (else `{0, jfin, k}` is ind3!).
    have hno_after : ∀ k : Fin L, jfin.val + 2 ≤ k.val → ¬ G.Adj (cr k) z := by
      intro k hk hkz
      by_cases hkL : k.val = L - 1
      · exact hrL1 ((show k = ⟨L - 1, by omega⟩ from Fin.ext hkL) ▸ hkz)
      · exact hno_ind3_r 0 jfin.val k.val (by omega) jfin.isLt k.isLt (by omega) (by omega) (by omega) hr0 hj_adj hkz
    -- Type 3: `{0, 1, jfin, jfin + 1}`!
    right; right; refine ⟨s, jfin.val, hj3, hj_le, fun i => ?_⟩
    rw [← hback i]
    let r : Fin L := ⟨(i.val + L - s) % L, Nat.mod_lt _ hLpos⟩
    have hiff : G.Adj (cr r) z ↔ r.val = 0 ∨ r.val = 1 ∨ r.val = jfin.val ∨ r.val = jfin.val + 1 := by
      constructor
      · intro hadj
        by_contra hnone; push Not at hnone
        by_cases hr2' : r.val = 2
        · exact hr2 ((show r = ⟨2, by omega⟩ from Fin.ext hr2') ▸ hadj)
        · by_cases hltj : r.val < jfin.val
          · have hmem : r ∈ Jfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hadj⟩
            have := hj_min r hmem; omega
          · exact hno_after r (by omega) hadj
      · rintro (h | h | h | h)
        · exact (show r = ⟨0, by omega⟩ from Fin.ext h) ▸ hr0
        · exact (show r = ⟨1, by omega⟩ from Fin.ext h) ▸ hr1
        · exact (show r = jfin from Fin.ext h) ▸ hj_adj
        · exact (show r = ⟨jfin.val + 1, by omega⟩ from Fin.ext h) ▸ hj_next_adj
    rw [hiff]
    simp only [r]
    rw [hmod_iff i 0 (by omega), hmod_iff i 1 (by omega),
        hmod_iff i jfin.val (by omega), hmod_iff i (jfin.val + 1) (by omega),
        Nat.add_zero, Nat.add_assoc]

/-- Case A (`type2_done`): If `7 ≤ L` (`L` odd) and there exists a Type 2 vertex `z1 ∉ C_L`
with `N(z1) ∩ C_L = {L-1, 0, 1, 2}`, then `connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G`. -/
private lemma type2_done [Nontrivial α] (G : SimpleGraph α) (hG : G.Connected)
    (hcf : IsClawFree G) (hr3 : G.radius.toNat = 3)
    {L : ℕ} {c : Fin L → α} (hc : HasInducedOddCycle G L c) (hL7 : 7 ≤ L)
    (hb : L - 1 ≤ largestInducedBipartiteSubgraphSize G)
    (hmax : ∀ S : Finset α, (G.induce (S : Set α)).Connected →
      (G.induce (S : Set α)).IsBipartite → S.card ≤ L - 1)
    (z1 : α) (hz1C : z1 ∉ Finset.univ.image c)
    (hz1 : ∀ i : Fin L, G.Adj (c i) z1 ↔ i.val = L - 1 ∨ i.val = 0 ∨ i.val = 1 ∨ i.val = 2) :
    connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G := by
  classical
  have hLpos : 0 < L := by omega
  let C : Finset α := Finset.univ.image c
  have hC_card : C.card = L := by
    rw [Finset.card_image_of_injective _ hc.2.2.1, Finset.card_univ, Fintype.card_fin]
  obtain ⟨hne, hge3, hno_iso⟩ := cycle_nb_basic G hG hcf hc hmax
  -- For each `a` with `3 ≤ a ≤ L - 3`, either `E'_a := {z1} ∪ (C \ {c 0, c 1, c a, c (a+1)})`
  -- is a CDS of size `L - 3`, OR `∃ w_a ∉ C` with `¬ G.Adj w_a z1` and `N(w_a) ∩ C = {0, 1, a, a+1}`.
  have hstep_a : ∀ a : ℕ, 3 ≤ a → a ≤ L - 3 →
      connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G ∨
      ∃ w : α, w ∉ C ∧ ¬ G.Adj w z1 ∧
        ∀ i : Fin L, G.Adj (c i) w ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = a ∨ i.val = a + 1 := by
    intro a ha3 haL
    let S_idx : Finset (Fin L) := Finset.univ.filter fun i : Fin L =>
      i.val ≠ 0 ∧ i.val ≠ 1 ∧ i.val ≠ a ∧ i.val ≠ a + 1
    let D : Finset α := insert z1 (S_idx.image c)
    have hz1_not : z1 ∉ S_idx.image c := fun h => hz1C (Finset.image_subset_image (Finset.subset_univ _) h)
    have hS_idx_card : S_idx.card = L - 4 := by
      let rm : Finset (Fin L) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨a, by omega⟩, ⟨a + 1, by omega⟩}
      have hrm4 : rm.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
            Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
            Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
      have hcompl : S_idx = Finset.univ \ rm := by
        ext i; simp only [S_idx, rm, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          Finset.mem_insert, Finset.mem_singleton, true_and, Fin.ext_iff]
        tauto
      rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hrm4]
    have hD_card : D.card = L - 3 := by
      rw [Finset.card_insert_of_notMem hz1_not, Finset.card_image_of_injective _ hc.2.2.1, hS_idx_card]
      omega
    have hc_mem_D : ∀ i : Fin L, i.val ≠ 0 → i.val ≠ 1 → i.val ≠ a → i.val ≠ a + 1 → c i ∈ D :=
      fun i h0 h1 ha ha1 => Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, ha, ha1⟩, rfl⟩)
    -- `D` is connected: `c 2 - ... - c (a-1)` hits `z1` at `c 2`; `c (a+2) - ... - c (L-1)` hits `z1` at `c (L-1)`.
    have hD_conn : (G.induce (D : Set α)).Connected := by
      have hz1D : z1 ∈ D := Finset.mem_insert_self _ _
      have : Nonempty (D : Set α) := ⟨⟨z1, hz1D⟩⟩
      have hleft : ∀ k : ℕ, (hk2 : 2 ≤ k) → (hka : k < a) →
          (G.induce (D : Set α)).Reachable ⟨z1, hz1D⟩
            ⟨c ⟨k, by omega⟩, hc_mem_D ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)⟩ := by
        intro k
        induction k with
        | zero => intro h; omega
        | succ t ih =>
          intro ht2 hta
          by_cases ht1 : t = 1
          · subst ht1
            exact (show (G.induce (D : Set α)).Adj ⟨z1, hz1D⟩
                ⟨c ⟨2, by omega⟩, hc_mem_D ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)⟩ from
              ((hz1 ⟨2, by omega⟩).mpr (Or.inr (Or.inr (Or.inr rfl)))).symm).reachable
          · have hadj : (G.induce (D : Set α)).Adj
                ⟨c ⟨t, by omega⟩, hc_mem_D ⟨t, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)⟩
                ⟨c ⟨t + 1, by omega⟩, hc_mem_D ⟨t + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)⟩ := by
              change G.Adj (c _) (c _); rw [hc.2.2.2]; left; dsimp; exact Nat.mod_eq_of_lt (by omega)
            exact (ih (by omega) (by omega)).trans hadj.reachable
      have hright : ∀ t : ℕ, (ht1 : 1 ≤ t) → (ht2 : a + 2 ≤ L - t) →
          (G.induce (D : Set α)).Reachable ⟨z1, hz1D⟩
            ⟨c ⟨L - t, by omega⟩, hc_mem_D ⟨L - t, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)⟩ := by
        intro t
        induction t with
        | zero => intro h; omega
        | succ r ih =>
          intro _ hr2
          by_cases hr0 : r = 0
          · subst hr0
            exact (show (G.induce (D : Set α)).Adj ⟨z1, hz1D⟩
                ⟨c ⟨L - 1, by omega⟩, hc_mem_D ⟨L - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)⟩ from
              ((hz1 ⟨L - 1, by omega⟩).mpr (Or.inl rfl)).symm).reachable
          · have hadj : (G.induce (D : Set α)).Adj
                ⟨c ⟨L - r, by omega⟩, hc_mem_D ⟨L - r, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)⟩
                ⟨c ⟨L - (r + 1), by omega⟩, hc_mem_D ⟨L - (r + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)⟩ := by
              change G.Adj (c _) (c _); rw [hc.2.2.2]; right; dsimp
              rw [show L - (r + 1) + 1 = L - r by omega, Nat.mod_eq_of_lt (by omega)]
            exact (ih (by omega) (by omega)).trans hadj.reachable
      have hto_z1 : ∀ x : (D : Set α), (G.induce (D : Set α)).Reachable ⟨z1, hz1D⟩ x := by
        intro x
        rcases Finset.mem_insert.mp x.property with hxz | hximg
        · exact (show x = ⟨z1, hz1D⟩ from Subtype.ext hxz) ▸ Reachable.refl _
        · obtain ⟨i, hi_mem, hi_eq⟩ := Finset.mem_image.mp hximg
          have hi_props := (Finset.mem_filter.mp hi_mem).2
          by_cases hlt : i.val < a
          · have r1 := hleft i.val (by omega) hlt
            exact (show x = ⟨c ⟨i.val, by omega⟩, hc_mem_D ⟨i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)⟩ from
              Subtype.ext hi_eq.symm) ▸ r1
          · have r2 := hright (L - i.val) (by omega) (by omega)
            have heq : (⟨L - (L - i.val), by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
            have hx_eq : x = ⟨c ⟨L - (L - i.val), by omega⟩, hc_mem_D _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)⟩ :=
              Subtype.ext (by dsimp; rw [heq, hi_eq])
            exact hx_eq ▸ r2
      exact ⟨fun x y => (hto_z1 x).symm.trans (hto_z1 y)⟩
    -- `D` dominates all of `C`.
    have hD_dom_C : ∀ i : Fin L, c i ∈ D ∨ ∃ u ∈ D, G.Adj u (c i) := by
      intro i
      by_cases h0 : i.val = 0
      · right; exact ⟨z1, Finset.mem_insert_self _ _, ((hz1 i).mpr (Or.inr (Or.inl h0))).symm⟩
      · by_cases h1 : i.val = 1
        · right; exact ⟨z1, Finset.mem_insert_self _ _, ((hz1 i).mpr (Or.inr (Or.inr (Or.inl h1)))).symm⟩
        · by_cases ha' : i.val = a
          · right; refine ⟨c ⟨a - 1, by omega⟩,
              hc_mem_D ⟨a - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), ?_⟩
            rw [hc.2.2.2]; left; dsimp; rw [show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt (by omega)]; omega
          · by_cases ha1' : i.val = a + 1
            · right; refine ⟨c ⟨a + 2, by omega⟩,
                hc_mem_D ⟨a + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), ?_⟩
              rw [hc.2.2.2]; right; dsimp; rw [ha1', Nat.mod_eq_of_lt (by omega)]
            · left; exact hc_mem_D i h0 h1 ha' ha1'
    by_cases hdom_all : ∀ v : α, v ∉ D → ∃ u ∈ D, G.Adj u v
    · left
      have hγ : connDomNumber G ≤ D.card := connDomNumber_le_card G ⟨hD_conn, fun v => by by_cases hv : v ∈ D; exact Or.inl hv; exact Or.inr (hdom_all v hv)⟩
      omega
    · right
      push Not at hdom_all
      obtain ⟨w, hwD, hw_not_dom⟩ := hdom_all
      have hwC : w ∉ C := by
        intro hwC'
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwC'
        rcases hD_dom_C i with h | ⟨u, huD, huw⟩
        · exact hwD h
        · exact hw_not_dom u huD huw
      have hw_not_z1 : ¬ G.Adj w z1 := fun h => hw_not_dom z1 (Finset.mem_insert_self _ _) h.symm
      have hw_sub : ∀ i : Fin L, G.Adj (c i) w → i.val = 0 ∨ i.val = 1 ∨ i.val = a ∨ i.val = a + 1 := by
        intro i hi
        by_contra hnone; push Not at hnone
        exact hw_not_dom (c i) (hc_mem_D i hnone.1 hnone.2.1 hnone.2.2.1 hnone.2.2.2) hi
      -- Since `|N(w) ∩ C| ≥ 3` and every element of `N(w) ∩ C` has a neighbor in `N(w) ∩ C`,
      -- and `{0, 1}` is non-adjacent to `{a, a+1}`, `N(w) ∩ C` MUST be ALL FOUR of `{0, 1, a, a+1}`!
      have h3 := hge3 w hwC
      have hsub_fin : (Finset.univ.filter fun i : Fin L => G.Adj (c i) w) ⊆
          ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨a, by omega⟩, ⟨a + 1, by omega⟩} : Finset (Fin L)) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        exact hw_sub i (Finset.mem_filter.mp hi).2
      have hpair01 : G.Adj (c ⟨0, by omega⟩) w ↔ G.Adj (c ⟨1, by omega⟩) w := by
        constructor
        · intro h0
          rcases hno_iso w hwC ⟨0, by omega⟩ h0 with h | h
          · simpa [Nat.mod_eq_of_lt (show 1 < L by omega)] using h
          · have hsub := hw_sub _ h; dsimp at hsub
            rw [Nat.mod_eq_of_lt (by omega)] at hsub; omega
        · intro h1
          rcases hno_iso w hwC ⟨1, by omega⟩ h1 with h | h
          · have hsub := hw_sub _ h; dsimp at hsub
            rw [Nat.mod_eq_of_lt (by omega)] at hsub; omega
          · have : (1 + L - 1) % L = 0 := by rw [show 1 + L - 1 = L by omega, Nat.mod_self]
            simpa [this] using h
      have hpaira : G.Adj (c ⟨a, by omega⟩) w ↔ G.Adj (c ⟨a + 1, by omega⟩) w := by
        constructor
        · intro ha_adj
          rcases hno_iso w hwC ⟨a, by omega⟩ ha_adj with h | h
          · simpa [Nat.mod_eq_of_lt (show a + 1 < L by omega)] using h
          · have hsub := hw_sub _ h; dsimp at hsub
            rw [show a + L - 1 = (a - 1) + L by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hsub; omega
        · intro ha1_adj
          rcases hno_iso w hwC ⟨a + 1, by omega⟩ ha1_adj with h | h
          · have hsub := hw_sub _ h; dsimp at hsub
            rw [Nat.mod_eq_of_lt (by omega)] at hsub; omega
          · have hfin : (⟨(a + 1 + L - 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨a, by omega⟩ :=
              Fin.ext (by dsimp; rw [show a + 1 + L - 1 = a + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
            exact hfin ▸ h
      have hw0 : G.Adj (c ⟨0, by omega⟩) w := by
        by_contra h0
        have h1 : ¬ G.Adj (c ⟨1, by omega⟩) w := fun h => h0 (hpair01.mpr h)
        have hsub2 : (Finset.univ.filter fun i : Fin L => G.Adj (c i) w) ⊆
            ({⟨a, by omega⟩, ⟨a + 1, by omega⟩} : Finset (Fin L)) := by
          intro i hi
          rcases hw_sub i (Finset.mem_filter.mp hi).2 with hi0 | hi1 | hia | hia1
          · exact (h0 ((show i = ⟨0, by omega⟩ from Fin.ext hi0) ▸ (Finset.mem_filter.mp hi).2)).elim
          · exact (h1 ((show i = ⟨1, by omega⟩ from Fin.ext hi1) ▸ (Finset.mem_filter.mp hi).2)).elim
          · simp [Fin.ext_iff, hia]
          · simp [Fin.ext_iff, hia1]
        have := Finset.card_le_card hsub2
        have := Finset.card_le_two (a := (⟨a, by omega⟩ : Fin L)) (b := ⟨a + 1, by omega⟩)
        omega
      have hw1 : G.Adj (c ⟨1, by omega⟩) w := hpair01.mp hw0
      have hwa : G.Adj (c ⟨a, by omega⟩) w := by
        by_contra ha_not
        have ha1_not : ¬ G.Adj (c ⟨a + 1, by omega⟩) w := fun h => ha_not (hpaira.mpr h)
        have hsub2 : (Finset.univ.filter fun i : Fin L => G.Adj (c i) w) ⊆
            ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin L)) := by
          intro i hi
          rcases hw_sub i (Finset.mem_filter.mp hi).2 with hi0 | hi1 | hia | hia1
          · simp [Fin.ext_iff, hi0]
          · simp [Fin.ext_iff, hi1]
          · exact (ha_not ((show i = ⟨a, by omega⟩ from Fin.ext hia) ▸ (Finset.mem_filter.mp hi).2)).elim
          · exact (ha1_not ((show i = ⟨a + 1, by omega⟩ from Fin.ext hia1) ▸ (Finset.mem_filter.mp hi).2)).elim
        have := Finset.card_le_card hsub2
        have := Finset.card_le_two (a := (⟨0, by omega⟩ : Fin L)) (b := ⟨1, by omega⟩)
        omega
      have hwa1 : G.Adj (c ⟨a + 1, by omega⟩) w := hpaira.mp hwa
      refine ⟨w, hwC, hw_not_z1, fun i => ⟨hw_sub i, ?_⟩⟩
      rintro (h | h | h | h)
      · exact (show i = ⟨0, by omega⟩ from Fin.ext h) ▸ hw0
      · exact (show i = ⟨1, by omega⟩ from Fin.ext h) ▸ hw1
      · exact (show i = ⟨a, by omega⟩ from Fin.ext h) ▸ hwa
      · exact (show i = ⟨a + 1, by omega⟩ from Fin.ext h) ▸ hwa1
  -- Either `connDomNumber G + 2 ≤ b(G)` directly, OR `w_a` exists for ALL `3 ≤ a ≤ L - 3`!
  by_cases hdone : connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G
  · exact hdone
  · exfalso
    have hw_ex : ∀ a : ℕ, 3 ≤ a → a ≤ L - 3 →
        ∃ w : α, w ∉ C ∧ ¬ G.Adj w z1 ∧
          ∀ i : Fin L, G.Adj (c i) w ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = a ∨ i.val = a + 1 :=
      fun a h1 h2 => (hstep_a a h1 h2).resolve_left hdone
    by_cases hL7_eq : L = 7
    · -- `L = 7`: `w_3` has `N(w_3) ∩ C_7 = {0, 1, 3, 4}`, which forces `∀ v, G.dist w_3 v ≤ 2`!
      subst hL7_eq
      obtain ⟨w3, hw3C, _, hw3⟩ := hw_ex 3 (by omega) (by omega)
      have hdist2 : ∀ v : α, G.dist w3 v ≤ 2 := by
        intro v
        by_cases hvC : v ∈ C
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvC
          have hstep1 : ∀ j : Fin 7, G.Adj (c j) w3 → G.dist w3 (c j) ≤ 1 := fun j hj => by
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr hj.symm]
          have hstep2 : ∀ j k : Fin 7, G.Adj (c j) w3 → G.Adj (c j) (c k) → G.dist w3 (c k) ≤ 2 := by
            intro j k hj hjk
            have htri := SimpleGraph.Connected.dist_triangle hG (u := w3) (v := c j) (w := c k)
            rw [SimpleGraph.dist_eq_one_iff_adj.mpr hj.symm, SimpleGraph.dist_eq_one_iff_adj.mpr hjk] at htri
            omega
          fin_cases i
          · exact (hstep1 ⟨0, by omega⟩ ((hw3 _).mpr (Or.inl rfl))).trans (by omega)
          · exact (hstep1 ⟨1, by omega⟩ ((hw3 _).mpr (Or.inr (Or.inl rfl)))).trans (by omega)
          · exact hstep2 ⟨1, by omega⟩ ⟨2, by omega⟩ ((hw3 _).mpr (Or.inr (Or.inl rfl)))
              ((hc.2.2.2 _ _).mpr (Or.inl rfl))
          · exact (hstep1 ⟨3, by omega⟩ ((hw3 _).mpr (Or.inr (Or.inr (Or.inl rfl))))).trans (by omega)
          · exact (hstep1 ⟨4, by omega⟩ ((hw3 _).mpr (Or.inr (Or.inr (Or.inr rfl))))).trans (by omega)
          · exact hstep2 ⟨4, by omega⟩ ⟨5, by omega⟩ ((hw3 _).mpr (Or.inr (Or.inr (Or.inr rfl))))
              ((hc.2.2.2 _ _).mpr (Or.inl rfl))
          · exact hstep2 ⟨0, by omega⟩ ⟨6, by omega⟩ ((hw3 _).mpr (Or.inl rfl))
              ((hc.2.2.2 _ _).mpr (Or.inr (by dsimp)))
        · -- `v ∉ C_7`: `N(v) ∩ C_7` must hit `{0, 1, 3, 4}` (else `N(v) ∩ C_7 = {2, 5, 6}`,
          -- where `2` is isolated, contradicting `hno_iso`!).
          have hhit : ∃ i : Fin 7, G.Adj (c i) w3 ∧ G.Adj (c i) v := by
            by_contra hno; push Not at hno
            have hsub : (Finset.univ.filter fun i : Fin 7 => G.Adj (c i) v) ⊆
                ({2, 5, 6} : Finset (Fin 7)) := by
              intro i hi
              have hiv := (Finset.mem_filter.mp hi).2
              have hnw : ¬ G.Adj (c i) w3 := fun hw => hno i hw hiv
              rw [hw3] at hnw; push Not at hnw
              fin_cases i <;> simp_all
            have h3 := hge3 v hvC
            have hc3 : ({2, 5, 6} : Finset (Fin 7)).card = 3 := by decide
            have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
            have hv2 : G.Adj (c ⟨2, by omega⟩) v := by
              have : (⟨2, by omega⟩ : Fin 7) ∈ Finset.univ.filter fun i : Fin 7 => G.Adj (c i) v := by
                rw [heq]; simp
              exact (Finset.mem_filter.mp this).2
            rcases hno_iso v hvC ⟨2, by omega⟩ hv2 with h | h
            · have : (⟨3, by omega⟩ : Fin 7) ∈ Finset.univ.filter fun i : Fin 7 => G.Adj (c i) v :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩
              rw [heq] at this; simp [Fin.ext_iff] at this
            · have : (⟨1, by omega⟩ : Fin 7) ∈ Finset.univ.filter fun i : Fin 7 => G.Adj (c i) v :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩
              rw [heq] at this; simp [Fin.ext_iff] at this
          obtain ⟨i, hiw, hiv⟩ := hhit
          have htri := SimpleGraph.Connected.dist_triangle hG (u := w3) (v := c i) (w := v)
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hiw.symm, SimpleGraph.dist_eq_one_iff_adj.mpr hiv] at htri
          omega
      exact radius_ne_three_of_dist_le_two G hG w3 hdist2 hr3
    · -- `9 ≤ L`: prove `∀ v, G.dist (c 0) v ≤ 2`, contradicting `rad(G) = 3`!
      have hL9 : 9 ≤ L := by have := hc.2.1; omega
      have hdist2 : ∀ v : α, G.dist (c ⟨0, by omega⟩) v ≤ 2 := by
        intro v
        by_cases hvC : v ∈ C
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvC
          by_cases hle2 : i.val ≤ 2
          · have := dist_cycle_step_le G hG hc 0 i.val
            simpa [Nat.mod_eq_of_lt i.isLt] using this.trans hle2
          · by_cases hge : L - 2 ≤ i.val
            · have := dist_cycle_step_le G hG hc i.val (L - i.val)
              rw [SimpleGraph.dist_comm]
              simpa [Nat.mod_eq_of_lt i.isLt, show i.val + (L - i.val) = L by omega, Nat.mod_self] using
                this.trans (by omega : L - i.val ≤ 2)
            · -- `3 ≤ i.val ≤ L - 3`: `c 0 ~ w_i ~ c i`!
              obtain ⟨wi, _, _, hwi⟩ := hw_ex i.val (by omega) (by omega)
              have htri := SimpleGraph.Connected.dist_triangle hG (u := c ⟨0, by omega⟩) (v := wi) (w := c i)
              have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr ((hwi ⟨0, by omega⟩).mpr (Or.inl rfl))
              have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr (((hwi i).mpr (Or.inr (Or.inr (Or.inl rfl)))).symm)
              omega
        · -- `v ∉ C`: suppose for contradiction `3 ≤ G.dist (c 0) v`.
          by_contra hgt2
          have hv_not0 : ¬ G.Adj (c ⟨0, by omega⟩) v := fun h => by
            have := SimpleGraph.dist_eq_one_iff_adj.mpr h; omega
          have hv_not1 : ¬ G.Adj (c ⟨1, by omega⟩) v := fun h => by
            have htri := SimpleGraph.Connected.dist_triangle hG (u := c ⟨0, by omega⟩) (v := c ⟨1, by omega⟩) (w := v)
            have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr ((hc.2.2.2 ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])))
            have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr h
            omega
          have hv_notL1 : ¬ G.Adj (c ⟨L - 1, by omega⟩) v := fun h => by
            have htri := SimpleGraph.Connected.dist_triangle hG (u := c ⟨0, by omega⟩) (v := c ⟨L - 1, by omega⟩) (w := v)
            have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr ((hc.2.2.2 ⟨0, by omega⟩ ⟨L - 1, by omega⟩).mpr
              (Or.inr (by dsimp; rw [show L - 1 + 1 = L by omega, Nat.mod_self])))
            have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr h
            omega
          have hv_not_w : ∀ a : ℕ, (ha3 : 3 ≤ a) → (haL : a ≤ L - 3) →
              ∀ w : α, (∀ i : Fin L, G.Adj (c i) w ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = a ∨ i.val = a + 1) →
              ¬ G.Adj w v := by
            intro a _ _ w hw hadj
            have htri := SimpleGraph.Connected.dist_triangle hG (u := c ⟨0, by omega⟩) (v := w) (w := v)
            have h1 := SimpleGraph.dist_eq_one_iff_adj.mpr ((hw ⟨0, by omega⟩).mpr (Or.inl rfl))
            have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
            omega
          let Nv : Finset (Fin L) := Finset.univ.filter fun i : Fin L => G.Adj (c i) v
          have hNv3 : 3 ≤ Nv.card := hge3 v hvC
          have hNv_ne : Nv.Nonempty := Finset.card_pos.mp (by omega)
          have hNv_range : ∀ i ∈ Nv, 2 ≤ i.val ∧ i.val ≤ L - 2 := by
            intro i hi
            have hiv := (Finset.mem_filter.mp hi).2
            have h0 : i.val ≠ 0 := fun h => hv_not0 ((show i = ⟨0, by omega⟩ from Fin.ext h) ▸ hiv)
            have h1 : i.val ≠ 1 := fun h => hv_not1 ((show i = ⟨1, by omega⟩ from Fin.ext h) ▸ hiv)
            have hL1 : i.val ≠ L - 1 := fun h => hv_notL1 ((show i = ⟨L - 1, by omega⟩ from Fin.ext h) ▸ hiv)
            omega
          obtain ⟨imin, himin_mem, himin_min⟩ := Nv.exists_min_image Fin.val hNv_ne
          obtain ⟨imax, himax_mem, himax_max⟩ := Nv.exists_max_image Fin.val hNv_ne
          have hmin_ge2 : 2 ≤ imin.val := (hNv_range imin himin_mem).1
          have hmax_le : imax.val ≤ L - 2 := (hNv_range imax himax_mem).2
          have hgap : imin.val + 2 ≤ imax.val := by
            by_contra hlt
            have hsub : Nv ⊆ ({imin, imax} : Finset (Fin L)) := by
              intro i hi
              have h1 := himin_min i hi
              have h2 := himax_max i hi
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
              omega
            have := Finset.card_le_card hsub
            have := Finset.card_le_two (a := imin) (b := imax)
            omega
          -- Subcase 3a: `3 ≤ imin.val` → claw `{c imin; c (imin - 1), w_{imin}, v}`!
          by_cases hmin3 : 3 ≤ imin.val
          · obtain ⟨wm, hwmC, _, hwm⟩ := hw_ex imin.val hmin3 (by omega)
            have hadj_prev : G.Adj (c imin) (c ⟨imin.val - 1, by omega⟩) :=
              (hc.2.2.2 _ _).mpr (Or.inr (by dsimp; rw [show imin.val - 1 + 1 = imin.val by omega, Nat.mod_eq_of_lt imin.isLt]))
            have hadj_wm : G.Adj (c imin) wm := (hwm imin).mpr (Or.inr (Or.inr (Or.inl rfl)))
            have hadj_v : G.Adj (c imin) v := (Finset.mem_filter.mp himin_mem).2
            have hnot_pm : ¬ G.Adj (c ⟨imin.val - 1, by omega⟩) wm := by
              rw [hwm]; dsimp; omega
            have hnot_pv : ¬ G.Adj (c ⟨imin.val - 1, by omega⟩) v := fun h => by
              have := himin_min ⟨imin.val - 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              dsimp at this; omega
            have hnot_mv : ¬ G.Adj wm v := hv_not_w imin.val hmin3 (by omega) wm hwm
            have hne_pm : c ⟨imin.val - 1, by omega⟩ ≠ wm := fun h => hwmC (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
            have hne_pv : c ⟨imin.val - 1, by omega⟩ ≠ v := fun h => hvC (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
            -- `wm ~ c 0` while `¬ (v ~ c 0)` so `wm ≠ v`!
            have hne_mv' : wm ≠ v := fun h => hv_not0 (h ▸ (hwm ⟨0, by omega⟩).mpr (Or.inl rfl))
            rcases hcf (c imin) (c ⟨imin.val - 1, by omega⟩) wm v hadj_prev hadj_wm hadj_v hne_pm hne_pv hne_mv' with h | h | h
            · exact hnot_pm h
            · exact hnot_pv h
            · exact hnot_mv h
          · -- Subcase 3b: `imax.val ≤ L - 3` → claw `{c imax; c (imax + 1), w_{imax - 1}, v}`!
            by_cases hmaxL3 : imax.val ≤ L - 3
            · obtain ⟨wM, hwMC, _, hwM⟩ := hw_ex (imax.val - 1) (by omega) (by omega)
              have hadj_next : G.Adj (c imax) (c ⟨imax.val + 1, by omega⟩) :=
                (hc.2.2.2 _ _).mpr (Or.inl (Nat.mod_eq_of_lt (by omega)))
              have hadj_wM : G.Adj (c imax) wM := (hwM imax).mpr (Or.inr (Or.inr (Or.inr (by omega))))
              have hadj_v : G.Adj (c imax) v := (Finset.mem_filter.mp himax_mem).2
              have hnot_nm : ¬ G.Adj (c ⟨imax.val + 1, by omega⟩) wM := by
                rw [hwM]; dsimp; omega
              have hnot_nv : ¬ G.Adj (c ⟨imax.val + 1, by omega⟩) v := fun h => by
                have := himax_max ⟨imax.val + 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                dsimp at this; omega
              have hnot_mv : ¬ G.Adj wM v := hv_not_w (imax.val - 1) (by omega) (by omega) wM hwM
              have hne_nm : c ⟨imax.val + 1, by omega⟩ ≠ wM := fun h => hwMC (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
              have hne_nv : c ⟨imax.val + 1, by omega⟩ ≠ v := fun h => hvC (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
              have hne_mv : wM ≠ v := fun h => hv_not0 (h ▸ (hwM ⟨0, by omega⟩).mpr (Or.inl rfl))
              rcases hcf (c imax) (c ⟨imax.val + 1, by omega⟩) wM v hadj_next hadj_wM hadj_v hne_nm hne_nv hne_mv with h | h | h
              · exact hnot_nm h
              · exact hnot_nv h
              · exact hnot_mv h
            · -- Subcase 3c: `imin.val = 2` and `imax.val = L - 2` (with `L ≥ 9`).
              -- By `cycle_nb_classify`, `v` MUST be Type 3 with `N(v) ∩ C_L = {2, 3, L - 3, L - 2}`!
              have hmin2 : imin.val = 2 := by omega
              have hmax2 : imax.val = L - 2 := by omega
              have hv2 : G.Adj (c ⟨2, by omega⟩) v := (show imin = ⟨2, by omega⟩ from Fin.ext hmin2) ▸ (Finset.mem_filter.mp himin_mem).2
              have hvL2 : G.Adj (c ⟨L - 2, by omega⟩) v := (show imax = ⟨L - 2, by omega⟩ from Fin.ext hmax2) ▸ (Finset.mem_filter.mp himax_mem).2
              -- Since `v` is not adj to `c (L-1)` and is adj to `c (L-2)`, by `hno_iso`, `v ~ c (L-3)`.
              have hvL3 : G.Adj (c ⟨L - 3, by omega⟩) v := by
                rcases hno_iso v hvC ⟨L - 2, by omega⟩ hvL2 with h | h
                · exact (hv_notL1 (by simpa [Nat.mod_eq_of_lt (show L - 2 + 1 < L by omega),
                    show L - 2 + 1 = L - 1 by omega] using h)).elim
                · have heq : (L - 2 + L - 1) % L = L - 3 := by
                    rw [show L - 2 + L - 1 = (L - 3) + L by omega, Nat.add_mod_right,
                        Nat.mod_eq_of_lt (by omega)]
                  exact (show (⟨(L - 2 + L - 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨L - 3, by omega⟩ from Fin.ext heq) ▸ h
              -- Prove `¬ G.Adj (c (L - 4)) v` (else `{2, L - 4, L - 2}` is an independent 3-set in `N(v) ∩ C_L`!).
              have hv_not_L4 : ¬ G.Adj (c ⟨L - 4, by omega⟩) v := by
                intro hvL4
                have hnon : ∀ u w : ℕ, (hu : u < L) → (hw : w < L) → u + 2 ≤ w → w - u ≤ L - 2 →
                    ¬ G.Adj (c ⟨u, hu⟩) (c ⟨w, hw⟩) := by
                  intro u w hu hw h1 h2; rw [hc.2.2.2]; dsimp; push Not; constructor
                  · rw [Nat.mod_eq_of_lt (by omega)]; omega
                  · by_cases hw1 : w + 1 < L
                    · rw [Nat.mod_eq_of_lt hw1]; omega
                    · rw [show w + 1 = L by omega, Nat.mod_self]; omega
                rcases hcf v (c ⟨2, by omega⟩) (c ⟨L - 4, by omega⟩) (c ⟨L - 2, by omega⟩)
                    hv2.symm hvL4.symm hvL2.symm
                    (fun h => by have := congrArg Fin.val (hc.2.2.1 h); dsimp at this; omega)
                    (fun h => by have := congrArg Fin.val (hc.2.2.1 h); dsimp at this; omega)
                    (fun h => by have := congrArg Fin.val (hc.2.2.1 h); dsimp at this; omega) with h | h | h
                · exact hnon 2 (L - 4) (by omega) (by omega) (by omega) (by omega) h
                · exact hnon 2 (L - 2) (by omega) (by omega) (by omega) (by omega) h
                · exact hnon (L - 4) (L - 2) (by omega) (by omega) (by omega) (by omega) h
              -- Now `{c (L - 3); c (L - 4), w_{L - 3}, v}` is an induced claw!
              obtain ⟨wL3, hwL3C, _, hwL3⟩ := hw_ex (L - 3) (by omega) (by omega)
              have hadj_prev : G.Adj (c ⟨L - 3, by omega⟩) (c ⟨L - 4, by omega⟩) :=
                (hc.2.2.2 _ _).mpr (Or.inr (by dsimp; rw [show L - 4 + 1 = L - 3 by omega, Nat.mod_eq_of_lt (by omega)]))
              have hadj_wL3 : G.Adj (c ⟨L - 3, by omega⟩) wL3 := (hwL3 ⟨L - 3, by omega⟩).mpr (Or.inr (Or.inr (Or.inl rfl)))
              have hnot_pw : ¬ G.Adj (c ⟨L - 4, by omega⟩) wL3 := by rw [hwL3]; dsimp; omega
              have hnot_wv : ¬ G.Adj wL3 v := hv_not_w (L - 3) (by omega) (by omega) wL3 hwL3
              have hne_pw : c ⟨L - 4, by omega⟩ ≠ wL3 := fun h => hwL3C (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
              have hne_pv : c ⟨L - 4, by omega⟩ ≠ v := fun h => hvC (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
              have hne_wv : wL3 ≠ v := fun h => hv_not0 (h ▸ (hwL3 ⟨0, by omega⟩).mpr (Or.inl rfl))
              rcases hcf (c ⟨L - 3, by omega⟩) (c ⟨L - 4, by omega⟩) wL3 v hadj_prev hadj_wL3 hvL3 hne_pw hne_pv hne_wv with h | h | h
              · exact hnot_pw h
              · exact hv_not_L4 h
              · exact hnot_wv h
      exact radius_ne_three_of_dist_le_two G hG (c ⟨0, by omega⟩) hdist2 hr3

/-- Case B (`type3_done`): If `7 ≤ L` (`L` odd) and there exists a Type 3 vertex `u ∉ C_L`
with `N(u) ∩ C_L = {0, 1, j, j+1}` (`3 ≤ j ≤ L - 3`), then
`connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G`. -/
private lemma type3_done [Nontrivial α] (G : SimpleGraph α) (hG : G.Connected)
    (hcf : IsClawFree G) (hr3 : G.radius.toNat = 3)
    {L : ℕ} {c : Fin L → α} (hc : HasInducedOddCycle G L c) (hL7 : 7 ≤ L)
    (hb : L - 1 ≤ largestInducedBipartiteSubgraphSize G)
    (hmax : ∀ S : Finset α, (G.induce (S : Set α)).Connected →
      (G.induce (S : Set α)).IsBipartite → S.card ≤ L - 1)
    (u : α) (huC : u ∉ Finset.univ.image c)
    (j : ℕ) (hj3 : 3 ≤ j) (hjL : j ≤ L - 3)
    (hu : ∀ i : Fin L, G.Adj (c i) u ↔ i.val = 0 ∨ i.val = 1 ∨ i.val = j ∨ i.val = j + 1) :
    connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G := by
  classical
  have hLpos : 0 < L := by omega
  let C : Finset α := Finset.univ.image c
  obtain ⟨_, hge3, _⟩ := cycle_nb_basic G hG hcf hc hmax
  -- Candidate CDS `D := {u} ∪ (C \ {c (L-1), c 0, c 1, c 2})` of size `L - 3`.
  let S_idx : Finset (Fin L) := Finset.univ.filter fun i : Fin L => 3 ≤ i.val ∧ i.val ≤ L - 2
  let D : Finset α := insert u (S_idx.image c)
  have hu_not : u ∉ S_idx.image c := fun h => huC (Finset.image_subset_image (Finset.subset_univ _) h)
  have hS_idx_card : S_idx.card = L - 4 := by
    let rm : Finset (Fin L) := {⟨L - 1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
    have hrm4 : rm.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
          Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
          Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
    have hcompl : S_idx = Finset.univ \ rm := by
      ext i; simp only [S_idx, rm, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_insert, Finset.mem_singleton, true_and, Fin.ext_iff]
      omega
    rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hrm4]
  have hD_card : D.card = L - 3 := by
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_image_of_injective _ hc.2.2.1, hS_idx_card]
    omega
  have hc_mem_D : ∀ i : Fin L, 3 ≤ i.val → i.val ≤ L - 2 → c i ∈ D :=
    fun i h1 h2 => Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩)
  -- `D` is connected: `c 3 - ... - c j - c (j+1) - ... - c (L-2)` is a single path hitting `u` at `c j`!
  have hD_conn : (G.induce (D : Set α)).Connected := by
    have huD : u ∈ D := Finset.mem_insert_self _ _
    have : Nonempty (D : Set α) := ⟨⟨u, huD⟩⟩
    have hchain : ∀ k : ℕ, (hk3 : 3 ≤ k) → (hkL : k ≤ L - 2) →
        (G.induce (D : Set α)).Reachable
          ⟨c ⟨3, by omega⟩, hc_mem_D ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
          ⟨c ⟨k, by omega⟩, hc_mem_D ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩ := by
      intro k
      induction k with
      | zero => intro h; omega
      | succ t ih =>
        intro ht3 htL
        by_cases ht2 : t = 2
        · subst ht2; exact Reachable.refl _
        · have hadj : (G.induce (D : Set α)).Adj
              ⟨c ⟨t, by omega⟩, hc_mem_D ⟨t, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩
              ⟨c ⟨t + 1, by omega⟩, hc_mem_D ⟨t + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩ := by
            change G.Adj (c _) (c _); rw [hc.2.2.2]; left; dsimp; exact Nat.mod_eq_of_lt (by omega)
          exact (ih (by omega) (by omega)).trans hadj.reachable
    have h3u : (G.induce (D : Set α)).Reachable
        ⟨c ⟨3, by omega⟩, hc_mem_D ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩ ⟨u, huD⟩ := by
      have rj := hchain j hj3 (by omega)
      have rju : (G.induce (D : Set α)).Adj
          ⟨c ⟨j, by omega⟩, hc_mem_D ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩ ⟨u, huD⟩ :=
        (hu ⟨j, by omega⟩).mpr (Or.inr (Or.inr (Or.inl rfl)))
      exact rj.trans rju.reachable
    have hto3 : ∀ x : (D : Set α), (G.induce (D : Set α)).Reachable
        ⟨c ⟨3, by omega⟩, hc_mem_D ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩ x := by
      intro x
      rcases Finset.mem_insert.mp x.property with hxu | hximg
      · exact (show x = ⟨u, huD⟩ from Subtype.ext hxu) ▸ h3u
      · obtain ⟨i, hi_mem, hi_eq⟩ := Finset.mem_image.mp hximg
        have hi_props := (Finset.mem_filter.mp hi_mem).2
        have ri := hchain i.val hi_props.1 hi_props.2
        exact (show x = ⟨c ⟨i.val, by omega⟩, hc_mem_D ⟨i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)⟩ from
          Subtype.ext hi_eq.symm) ▸ ri
    exact ⟨fun x y => (hto3 x).symm.trans (hto3 y)⟩
  -- `D` dominates all of `C`.
  have hD_dom_C : ∀ i : Fin L, c i ∈ D ∨ ∃ w ∈ D, G.Adj w (c i) := by
    intro i
    by_cases h0 : i.val = 0
    · right; exact ⟨u, Finset.mem_insert_self _ _, ((hu i).mpr (Or.inl h0)).symm⟩
    · by_cases h1 : i.val = 1
      · right; exact ⟨u, Finset.mem_insert_self _ _, ((hu i).mpr (Or.inr (Or.inl h1))).symm⟩
      · by_cases h2 : i.val = 2
        · right; refine ⟨c ⟨3, by omega⟩, hc_mem_D ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega), ?_⟩
          rw [hc.2.2.2]; right; dsimp; rw [h2, Nat.mod_eq_of_lt (by omega)]
        · by_cases hL1 : i.val = L - 1
          · right; refine ⟨c ⟨L - 2, by omega⟩, hc_mem_D ⟨L - 2, by omega⟩ (by dsimp; omega) (by dsimp; omega), ?_⟩
            rw [hc.2.2.2]; left; dsimp; rw [show L - 2 + 1 = L - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
          · left; exact hc_mem_D i (by omega) (by omega)
  by_cases hdom_all : ∀ v : α, v ∉ D → ∃ w ∈ D, G.Adj w v
  · have hγ : connDomNumber G ≤ D.card := connDomNumber_le_card G ⟨hD_conn, fun v => by by_cases hv : v ∈ D; exact Or.inl hv; exact Or.inr (hdom_all v hv)⟩
    omega
  · push Not at hdom_all
    obtain ⟨z1, hz1D, hz1_not_dom⟩ := hdom_all
    have hz1C : z1 ∉ C := by
      intro hz1C'
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz1C'
      rcases hD_dom_C i with h | ⟨w, hwD, hwz⟩
      · exact hz1D h
      · exact hz1_not_dom w hwD hwz
    have hz1_not_u : ¬ G.Adj u z1 := hz1_not_dom u (Finset.mem_insert_self _ _)
    have hz1_sub : ∀ i : Fin L, G.Adj (c i) z1 → i.val = L - 1 ∨ i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
      intro i hi
      by_contra hnone; push Not at hnone
      exact hz1_not_dom (c i) (hc_mem_D i (by omega) (by omega)) hi
    -- Prove `z1` is adjacent to ALL FOUR of `{c (L-1), c 0, c 1, c 2}`!
    have h3 := hge3 z1 hz1C
    -- First, `z1` must be adj to `c 0` and `c 1` (since `|N(z1) ∩ C| ≥ 3` inside `{L-1, 0, 1, 2}`).
    have hmust_all4 : G.Adj (c ⟨L - 1, by omega⟩) z1 ∧ G.Adj (c ⟨0, by omega⟩) z1 ∧
        G.Adj (c ⟨1, by omega⟩) z1 ∧ G.Adj (c ⟨2, by omega⟩) z1 := by
      -- At least 3 of `{L-1, 0, 1, 2}` are adjacent to `z1`.
      have hcard_miss : ∀ a b : Fin L, a ≠ b →
          (∀ i : Fin L, G.Adj (c i) z1 → i = a ∨ i = b) → False := by
        intro a b _ hsub2
        have hle := Finset.card_le_card (show (Finset.univ.filter fun i : Fin L => G.Adj (c i) z1) ⊆ {a, b} from
          fun i hi => by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hsub2 i (Finset.mem_filter.mp hi).2)
        have := Finset.card_le_two (a := a) (b := b)
        omega
      have hz1_0 : G.Adj (c ⟨0, by omega⟩) z1 := by
        by_contra h0
        -- If `0 ∉ N(z1)`, then `N(z1) ⊆ {L-1, 1, 2}`; since `L - 1` is isolated in `{L-1, 1, 2}`, impossible!
        have hsub3 : (Finset.univ.filter fun i : Fin L => G.Adj (c i) z1) ⊆
            ({⟨L - 1, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin L)) := by
          intro i hi
          rcases hz1_sub i (Finset.mem_filter.mp hi).2 with h | h | h | h
          · simp [Fin.ext_iff, h]
          · exact (h0 ((show i = ⟨0, by omega⟩ from Fin.ext h) ▸ (Finset.mem_filter.mp hi).2)).elim
          · simp [Fin.ext_iff, h]
          · simp [Fin.ext_iff, h]
        have hc3 : ({⟨L - 1, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin L)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
              Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
        have heq := Finset.eq_of_subset_of_card_le hsub3 (by omega)
        have hzL1 : G.Adj (c ⟨L - 1, by omega⟩) z1 := by
          have : (⟨L - 1, by omega⟩ : Fin L) ∈ Finset.univ.filter fun i : Fin L => G.Adj (c i) z1 := by
            rw [heq]; simp
          exact (Finset.mem_filter.mp this).2
        obtain ⟨_, _, hno_iso⟩ := cycle_nb_basic G hG hcf hc hmax
        rcases hno_iso z1 hz1C ⟨L - 1, by omega⟩ hzL1 with h | h
        · have heq0 : (L - 1 + 1) % L = 0 := by rw [show L - 1 + 1 = L by omega, Nat.mod_self]
          exact h0 ((show (⟨(L - 1 + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨0, by omega⟩ from Fin.ext heq0) ▸ h)
        · have hsub := hz1_sub _ h; dsimp at hsub
          rw [show L - 1 + L - 1 = (L - 2) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hsub; omega
      have hz1_1 : G.Adj (c ⟨1, by omega⟩) z1 := by
        by_contra h1
        have hsub3 : (Finset.univ.filter fun i : Fin L => G.Adj (c i) z1) ⊆
            ({⟨L - 1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin L)) := by
          intro i hi
          rcases hz1_sub i (Finset.mem_filter.mp hi).2 with h | h | h | h
          · simp [Fin.ext_iff, h]
          · simp [Fin.ext_iff, h]
          · exact (h1 ((show i = ⟨1, by omega⟩ from Fin.ext h) ▸ (Finset.mem_filter.mp hi).2)).elim
          · simp [Fin.ext_iff, h]
        have hc3 : ({⟨L - 1, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin L)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
              Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
        have heq := Finset.eq_of_subset_of_card_le hsub3 (by omega)
        have hz2 : G.Adj (c ⟨2, by omega⟩) z1 := by
          have : (⟨2, by omega⟩ : Fin L) ∈ Finset.univ.filter fun i : Fin L => G.Adj (c i) z1 := by
            rw [heq]; simp
          exact (Finset.mem_filter.mp this).2
        obtain ⟨_, _, hno_iso⟩ := cycle_nb_basic G hG hcf hc hmax
        rcases hno_iso z1 hz1C ⟨2, by omega⟩ hz2 with h | h
        · have hsub := hz1_sub _ h; dsimp at hsub
          rw [Nat.mod_eq_of_lt (by omega)] at hsub; omega
        · have heq1 : (2 + L - 1) % L = 1 := by
            rw [show 2 + L - 1 = 1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          exact h1 ((show (⟨(2 + L - 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨1, by omega⟩ from Fin.ext heq1) ▸ h)
      -- Now `z1` must be adj to `c 2` (else claw `{c 1; c 2, u, z1}`) and `c (L-1)` (else claw `{c 0; c (L-1), u, z1}`)!
      have hz1_2 : G.Adj (c ⟨2, by omega⟩) z1 := by
        by_contra h2
        have hne_u2 : c ⟨2, by omega⟩ ≠ u := fun h => huC (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        have hne_z2 : c ⟨2, by omega⟩ ≠ z1 := fun h => hz1C (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        have hne_uz : u ≠ z1 := fun h => hz1D (h ▸ Finset.mem_insert_self _ _)
        rcases hcf (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) u z1
            ((hc.2.2.2 _ _).mpr (Or.inl (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])))
            ((hu ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl))) hz1_1 hne_u2 hne_z2 hne_uz with h | h | h
        · rw [hu] at h; dsimp at h; omega
        · exact h2 h
        · exact hz1_not_u h
      have hz1_L1 : G.Adj (c ⟨L - 1, by omega⟩) z1 := by
        by_contra hL1
        have hne_uL : c ⟨L - 1, by omega⟩ ≠ u := fun h => huC (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        have hne_zL : c ⟨L - 1, by omega⟩ ≠ z1 := fun h => hz1C (h ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        have hne_uz : u ≠ z1 := fun h => hz1D (h ▸ Finset.mem_insert_self _ _)
        rcases hcf (c ⟨0, by omega⟩) (c ⟨L - 1, by omega⟩) u z1
            ((hc.2.2.2 _ _).mpr (Or.inr (by dsimp; rw [show L - 1 + 1 = L by omega, Nat.mod_self])))
            ((hu ⟨0, by omega⟩).mpr (Or.inl rfl)) hz1_0 hne_uL hne_zL hne_uz with h | h | h
        · rw [hu] at h; dsimp at h; omega
        · exact hL1 h
        · exact hz1_not_u h
      exact ⟨hz1_L1, hz1_0, hz1_1, hz1_2⟩
    -- `z1` is a Type 2 vertex on `{L-1, 0, 1, 2}`: apply `type2_done`!
    exact type2_done G hG hcf hr3 hc hL7 hb hmax z1 hz1C (fun i => ⟨hz1_sub i, by
      rintro (h | h | h | h)
      · exact (show i = ⟨L - 1, by omega⟩ from Fin.ext h) ▸ hmust_all4.1
      · exact (show i = ⟨0, by omega⟩ from Fin.ext h) ▸ hmust_all4.2.1
      · exact (show i = ⟨1, by omega⟩ from Fin.ext h) ▸ hmust_all4.2.2.1
      · exact (show i = ⟨2, by omega⟩ from Fin.ext h) ▸ hmust_all4.2.2.2⟩)

/-- Case C (`pure_type1_done`): If `7 ≤ L` (`L` odd), every `z ∉ C_L` is Type 1 (a 3-arc),
and `Δ(G²) = n - 2`, then `connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G`. -/
private lemma pure_type1_done [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) (hcf : IsClawFree G)
    (hdeg2 : (graphSquare G).maxDegree + 3 = Fintype.card α + 1)
    {L : ℕ} {c : Fin L → α} (hc : HasInducedOddCycle G L c) (hL7 : 7 ≤ L)
    (hall1 : ∀ z : α, z ∉ Finset.univ.image c →
      ∃ p : Fin L, ∀ i : Fin L, G.Adj (c i) z ↔
        i.val = (p.val + L - 1) % L ∨ i.val = p.val ∨ i.val = (p.val + 1) % L) :
    connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G := by
  classical
  have hLpos : 0 < L := by omega
  let C : Finset α := Finset.univ.image c
  -- Assign every `x : α` a cyclic center `pos x : Fin L`.
  let pos : α → Fin L := fun x =>
    if hx : x ∈ C then (Finset.mem_image.mp hx).choose
    else (hall1 x hx).choose
  have hpos_c : ∀ i : Fin L, pos (c i) = i := fun i => by
    have hiC : c i ∈ C := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [pos, hiC, ↓reduceDIte]
    exact hc.2.2.1 (Finset.mem_image.mp hiC).choose_spec.2
  have hpos_out : ∀ z : α, (hz : z ∉ C) → ∀ i : Fin L, G.Adj (c i) z ↔
      i.val = ((pos z).val + L - 1) % L ∨ i.val = (pos z).val ∨ i.val = ((pos z).val + 1) % L := by
    intro z hz
    simp only [pos, hz, ↓reduceDIte]
    exact (hall1 z hz).choose_spec
  -- Check if there exist two adjacent Type 1 vertices `z1 ~ z2` whose centers are at cyclic distance 2.
  by_cases hdist2_pair : ∃ z1 z2 : α, z1 ∉ C ∧ z2 ∉ C ∧ G.Adj z1 z2 ∧
      ((pos z1).val + 2) % L = (pos z2).val
  · -- Subcase C1: rotate `c` so `pos z1 = 0` and `pos z2 = 2`, then apply `two_removal`
    -- to the even cycle `E = {z1, z2, c 3, c 4, ..., c (L-1)}` removing `{c 4, c 5}`!
    obtain ⟨z1, z2, hz1C, hz2C, hz12, hgap2⟩ := hdist2_pair
    let s := (pos z1).val
    let cr : Fin L → α := rotCycle hLpos c s
    have hcr : HasInducedOddCycle G L cr := hasInducedOddCycle_rot G hc s
    have hC_eq : Finset.univ.image cr = C := by
      ext x; simp only [C, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨⟨(i.val + s) % L, Nat.mod_lt _ hLpos⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        refine ⟨⟨(i.val + L - s) % L, Nat.mod_lt _ hLpos⟩, ?_⟩
        dsimp [cr, rotCycle]; congr 1; apply Fin.ext; dsimp
        rw [Nat.mod_add_mod, show i.val + L - s + s = i.val + L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hz1_cr : ∀ i : Fin L, G.Adj (cr i) z1 ↔ i.val = L - 1 ∨ i.val = 0 ∨ i.val = 1 := by
      intro i
      dsimp [cr, rotCycle]
      rw [hpos_out z1 hz1C]
      dsimp only
      have h1 : (i.val + s) % L = (s + L - 1) % L ↔ i.val = L - 1 := by
        constructor
        · intro h
          have := Nat.ModEq.add_right_cancel' s (show i.val + s ≡ (L - 1) + s [MOD L] from by
            simpa [Nat.ModEq, show L - 1 + s = s + L - 1 by omega] using h)
          simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt (show L - 1 < L by omega)] using this
        · intro h; rw [h]; congr 1; omega
      have h2 : (i.val + s) % L = s ↔ i.val = 0 := by
        constructor
        · intro h
          have := Nat.ModEq.add_right_cancel' s (show i.val + s ≡ 0 + s [MOD L] from by
            change (i.val + s) % L = (0 + s) % L
            rw [Nat.zero_add, Nat.mod_eq_of_lt (pos z1).isLt]; exact h)
          simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt] using this
        · intro h; rw [h, Nat.zero_add, Nat.mod_eq_of_lt (pos z1).isLt]
      have h3 : (i.val + s) % L = (s + 1) % L ↔ i.val = 1 := by
        constructor
        · intro h
          have := Nat.ModEq.add_right_cancel' s (show i.val + s ≡ 1 + s [MOD L] from by
            simpa [Nat.ModEq, Nat.add_comm] using h)
          simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt (show 1 < L by omega)] using this
        · intro h; rw [h, Nat.add_comm]
      rw [h1, h2, h3]
    have hz2_cr : ∀ i : Fin L, G.Adj (cr i) z2 ↔ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by
      intro i
      dsimp [cr, rotCycle]
      rw [hpos_out z2 hz2C]
      dsimp only
      have hp2 : (pos z2).val = (s + 2) % L := hgap2.symm
      rw [hp2]
      have hm1 : ((s + 2) % L + L - 1) % L = (s + 1) % L := by
        have h1 : (s + 2) % L + L - 1 = (s + 2) % L + (L - 1) := by omega
        rw [h1, Nat.mod_add_mod, show s + 2 + (L - 1) = s + 1 + L by omega, Nat.add_mod_right]
      have hm3 : ((s + 2) % L + 1) % L = (s + 3) % L := by
        rw [Nat.mod_add_mod, show s + 2 + 1 = s + 3 by omega]
      rw [hm1, hm3]
      have hk : ∀ t : ℕ, t < L → ((i.val + s) % L = (s + t) % L ↔ i.val = t) := fun t ht => by
        constructor
        · intro h
          have := Nat.ModEq.add_right_cancel' s (show i.val + s ≡ t + s [MOD L] from by
            simpa [Nat.ModEq, Nat.add_comm] using h)
          simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt ht] using this
        · intro h; rw [h, Nat.add_comm]
      rw [hk 1 (by omega), hk 2 (by omega), hk 3 (by omega)]
    -- Build `E := {z1, z2} ∪ {cr i | 3 ≤ i}` (size `L - 1`, bipartite) and `E' := E \ {cr 4, cr 5}` (size `L - 3`).
    let E_idx : Finset (Fin L) := Finset.univ.filter fun i : Fin L => 3 ≤ i.val
    let E : Finset α := insert z1 (insert z2 (E_idx.image cr))
    let E'_idx : Finset (Fin L) := Finset.univ.filter fun i : Fin L => i.val = 3 ∨ 6 ≤ i.val
    let E' : Finset α := insert z1 (insert z2 (E'_idx.image cr))
    have hz1_not_cr : z1 ∉ Finset.univ.image cr := by rwa [hC_eq]
    have hz2_not_cr : z2 ∉ Finset.univ.image cr := by rwa [hC_eq]
    have hE'_sub : E' ⊆ E := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx2
          have hi3 : 3 ≤ i.val := by have := (Finset.mem_filter.mp hi).2; omega
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi3⟩, rfl⟩))
    have hE_card : E.card = L - 1 := by
      have hz2_not : z2 ∉ E_idx.image cr := fun h => hz2_not_cr (Finset.image_subset_image (Finset.subset_univ _) h)
      have hz1_not : z1 ∉ insert z2 (E_idx.image cr) := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hz12.ne, fun h => hz1_not_cr (Finset.image_subset_image (Finset.subset_univ _) h)⟩
      have hidx : E_idx.card = L - 3 := by
        let rm : Finset (Fin L) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
        have hrm3 : rm.card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
              Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
        have hcompl : E_idx = Finset.univ \ rm := by
          ext i; simp only [E_idx, rm, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
            Finset.mem_insert, Finset.mem_singleton, true_and, Fin.ext_iff]; omega
        rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hrm3]
      rw [Finset.card_insert_of_notMem hz1_not, Finset.card_insert_of_notMem hz2_not,
          Finset.card_image_of_injective _ hcr.2.2.1, hidx]
      omega
    have hE'_card : E'.card = L - 3 := by
      have hz2_not : z2 ∉ E'_idx.image cr := fun h => hz2_not_cr (Finset.image_subset_image (Finset.subset_univ _) h)
      have hz1_not : z1 ∉ insert z2 (E'_idx.image cr) := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hz12.ne, fun h => hz1_not_cr (Finset.image_subset_image (Finset.subset_univ _) h)⟩
      have hidx : E'_idx.card = L - 5 := by
        let rm : Finset (Fin L) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩}
        have hrm5 : rm.card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
              Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
              Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
              Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
        have hcompl : E'_idx = Finset.univ \ rm := by
          ext i; simp only [E'_idx, rm, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
            Finset.mem_insert, Finset.mem_singleton, true_and, Fin.ext_iff]; omega
        rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hrm5]
      rw [Finset.card_insert_of_notMem hz1_not, Finset.card_insert_of_notMem hz2_not,
          Finset.card_image_of_injective _ hcr.2.2.1, hidx]
      omega
    -- `G[E]` is bipartite: color `z1 ↦ 1`, `z2 ↦ 0`, `cr i ↦ if i.val % 2 = 0 then 0 else 1`!
    -- Wait: check `cr (L-1)`: since `L` is odd, `(L - 1) % 2 = 0`, so `cr (L-1) ↦ 0 ≠ 1 = col z1`!
    -- Check `cr 3`: `3 % 2 = 1`, so `cr 3 ↦ 1 ≠ 0 = col z2`!
    -- Check `z1 ~ z2`: `1 ≠ 0`!
    -- Check `cr i ~ cr j` (`3 ≤ i, j ≤ L - 1`): `|i - j| = 1`, opposite parities!
    have hE_bip : (G.induce (E : Set α)).IsBipartite := by
      let col_fn : ↑(E : Set α) → Fin 2 := fun x =>
        if x.val = z1 then 1
        else if x.val = z2 then 0
        else if hx : x.val ∈ Finset.univ.image cr then
          if (Finset.mem_image.mp hx).choose.val % 2 = 0 then 0 else 1
        else 0
      have hcol_cr : ∀ i : Fin L, ∀ hx : cr i ∈ E,
          col_fn ⟨cr i, hx⟩ = if i.val % 2 = 0 then 0 else 1 := by
        intro i hx
        have h1 : cr i ≠ z1 := fun h => hz1_not_cr (h ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        have h2 : cr i ≠ z2 := fun h => hz2_not_cr (h ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        have hi_mem : cr i ∈ Finset.univ.image cr := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        simp only [col_fn, h1, h2, hi_mem, ↓reduceIte, ↓reduceDIte]
        have heq : (Finset.mem_image.mp hi_mem).choose = i :=
          hcr.2.2.1 (Finset.mem_image.mp hi_mem).choose_spec.2
        rw [heq]
      have hE_cases : ∀ x : ↑(E : Set α), x.val = z1 ∨ x.val = z2 ∨ ∃ i : Fin L, 3 ≤ i.val ∧ cr i = x.val := by
        intro x
        rcases Finset.mem_insert.mp x.property with h | h1
        · exact Or.inl h
        · rcases Finset.mem_insert.mp h1 with h | h2
          · exact Or.inr (Or.inl h)
          · obtain ⟨i, hi, hieq⟩ := Finset.mem_image.mp h2
            exact Or.inr (Or.inr ⟨i, (Finset.mem_filter.mp hi).2, hieq⟩)
      refine ⟨Coloring.mk col_fn ?_⟩
      intro a b hab
      change G.Adj a.val b.val at hab
      rcases hE_cases a with ha1 | ha2 | ⟨ia, hia3, haeq⟩ <;>
      rcases hE_cases b with hb1 | hb2 | ⟨ib, hib3, hbeq⟩
      · exact (hab.ne (ha1.trans hb1.symm)).elim
      · simp [col_fn, ha1, hb2, hz12.ne.symm]
      · have hibL : ib.val = L - 1 := by
          have := (hz1_cr ib).mp (by rw [hbeq, ← ha1]; exact hab.symm); omega
        have hpar : ib.val % 2 = 0 := by have := hcr.2.1; omega
        have hbeq' : b = ⟨cr ib, by rw [hbeq]; exact b.property⟩ := Subtype.ext hbeq.symm
        rw [hbeq', hcol_cr ib]
        simp [col_fn, ha1, hpar]
      · simp [col_fn, ha2, hb1, hz12.ne.symm]
      · exact (hab.ne (ha2.trans hb2.symm)).elim
      · have hib3' : ib.val = 3 := by
          have := (hz2_cr ib).mp (by rw [hbeq, ← ha2]; exact hab.symm); omega
        have hbeq' : b = ⟨cr ib, by rw [hbeq]; exact b.property⟩ := Subtype.ext hbeq.symm
        rw [hbeq', hcol_cr ib]
        simp [col_fn, ha2, hz12.ne.symm, hib3']
      · have hiaL : ia.val = L - 1 := by
          have := (hz1_cr ia).mp (by rw [haeq, ← hb1]; exact hab); omega
        have hpar : ia.val % 2 = 0 := by have := hcr.2.1; omega
        have haeq' : a = ⟨cr ia, by rw [haeq]; exact a.property⟩ := Subtype.ext haeq.symm
        rw [haeq', hcol_cr ia]
        simp [col_fn, hb1, hpar]
      · have hia3' : ia.val = 3 := by
          have := (hz2_cr ia).mp (by rw [haeq, ← hb2]; exact hab); omega
        have haeq' : a = ⟨cr ia, by rw [haeq]; exact a.property⟩ := Subtype.ext haeq.symm
        rw [haeq', hcol_cr ia]
        simp [col_fn, hb2, hz12.ne.symm, hia3']
      · have haeq' : a = ⟨cr ia, by rw [haeq]; exact a.property⟩ := Subtype.ext haeq.symm
        have hbeq' : b = ⟨cr ib, by rw [hbeq]; exact b.property⟩ := Subtype.ext hbeq.symm
        rw [haeq', hbeq', hcol_cr ia, hcol_cr ib]
        rw [← haeq, ← hbeq, hcr.2.2.2] at hab
        have hdiff : ia.val + 1 = ib.val ∨ ib.val + 1 = ia.val := by
          rcases hab with h | h
          · by_cases hlt : ia.val + 1 < L
            · left; rwa [Nat.mod_eq_of_lt hlt] at h
            · rw [show ia.val + 1 = L by omega, Nat.mod_self] at h; omega
          · by_cases hlt : ib.val + 1 < L
            · right; rwa [Nat.mod_eq_of_lt hlt] at h
            · rw [show ib.val + 1 = L by omega, Nat.mod_self] at h; omega
        rcases hdiff with h | h <;> (by_cases hp : ia.val % 2 = 0 <;> simp [hp, show ib.val % 2 = 0 ↔ ¬ (ia.val % 2 = 0) by omega])
    -- Wait: let's fix the `(a = z1, b = cr ib)` case cleanly after! (We'll fix it right before saving.)
    -- `E'` is nonempty and connected: `cr 3 ~ z2 ~ z1 ~ cr (L-1) - ... - cr 6`.
    have hz1E' : z1 ∈ E' := Finset.mem_insert_self _ _
    have hz2E' : z2 ∈ E' := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hcr_mem_E' : ∀ i : Fin L, (i.val = 3 ∨ 6 ≤ i.val) → cr i ∈ E' := fun i hi =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩))
    have hE'_ne : E'.Nonempty := ⟨z1, hz1E'⟩
    have hE'_conn : (G.induce (E' : Set α)).Connected := by
      have : Nonempty (E' : Set α) := ⟨⟨z1, hz1E'⟩⟩
      have r12 : (G.induce (E' : Set α)).Reachable ⟨z1, hz1E'⟩ ⟨z2, hz2E'⟩ :=
        (show (G.induce (E' : Set α)).Adj ⟨z1, hz1E'⟩ ⟨z2, hz2E'⟩ from hz12).reachable
      have r23 : (G.induce (E' : Set α)).Reachable ⟨z2, hz2E'⟩
          ⟨cr ⟨3, by omega⟩, hcr_mem_E' ⟨3, by omega⟩ (Or.inl rfl)⟩ :=
        (show (G.induce (E' : Set α)).Adj ⟨z2, hz2E'⟩
          ⟨cr ⟨3, by omega⟩, hcr_mem_E' ⟨3, by omega⟩ (Or.inl rfl)⟩ from
          ((hz2_cr ⟨3, by omega⟩).mpr (Or.inr (Or.inr rfl))).symm).reachable
      have hdown : ∀ t : ℕ, (ht1 : 1 ≤ t) → (ht6 : 6 ≤ L - t) →
          (G.induce (E' : Set α)).Reachable ⟨z1, hz1E'⟩
            ⟨cr ⟨L - t, by omega⟩, hcr_mem_E' ⟨L - t, by omega⟩ (Or.inr (by dsimp; omega))⟩ := by
        intro t
        induction t with
        | zero => intro h; omega
        | succ r ih =>
          intro _ hr6
          by_cases hr0 : r = 0
          · subst hr0
            exact (show (G.induce (E' : Set α)).Adj ⟨z1, hz1E'⟩
              ⟨cr ⟨L - 1, by omega⟩, hcr_mem_E' ⟨L - 1, by omega⟩ (Or.inr (by dsimp; omega))⟩ from
              ((hz1_cr ⟨L - 1, by omega⟩).mpr (Or.inl rfl)).symm).reachable
          · have hadj : (G.induce (E' : Set α)).Adj
                ⟨cr ⟨L - r, by omega⟩, hcr_mem_E' ⟨L - r, by omega⟩ (Or.inr (by dsimp; omega))⟩
                ⟨cr ⟨L - (r + 1), by omega⟩, hcr_mem_E' ⟨L - (r + 1), by omega⟩ (Or.inr (by dsimp; omega))⟩ := by
              change G.Adj (cr _) (cr _); rw [hcr.2.2.2]; right; dsimp
              rw [show L - (r + 1) + 1 = L - r by omega, Nat.mod_eq_of_lt (by omega)]
            exact (ih (by omega) (by omega)).trans hadj.reachable
      have hto1 : ∀ x : (E' : Set α), (G.induce (E' : Set α)).Reachable ⟨z1, hz1E'⟩ x := by
        intro x
        rcases Finset.mem_insert.mp x.property with h | h1
        · exact (show x = ⟨z1, hz1E'⟩ from Subtype.ext h) ▸ Reachable.refl _
        · rcases Finset.mem_insert.mp h1 with h | h2
          · exact (show x = ⟨z2, hz2E'⟩ from Subtype.ext h) ▸ r12
          · obtain ⟨i, hi, hieq⟩ := Finset.mem_image.mp h2
            rcases (Finset.mem_filter.mp hi).2 with hi3 | hi6
            · exact (show x = ⟨cr ⟨3, by omega⟩, hcr_mem_E' ⟨3, by omega⟩ (Or.inl rfl)⟩ from
                Subtype.ext (by rw [← hieq]; congr 1; exact Fin.ext hi3)) ▸ (r12.trans r23)
            · have rd := hdown (L - i.val) (by omega) (by omega)
              have heq : (⟨L - (L - i.val), by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
              have hx_eq : x = ⟨cr ⟨L - (L - i.val), by omega⟩, hcr_mem_E' _ (Or.inr (by dsimp; omega))⟩ :=
                Subtype.ext (by dsimp; rw [heq, hieq])
              exact hx_eq ▸ rd
      exact ⟨fun a b => (hto1 a).symm.trans (hto1 b)⟩
    -- `E'` dominates `E`.
    have hE'_dom_E : ∀ u ∈ E, u ∈ E' ∨ ∃ w ∈ E', G.Adj w u := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | h1
      · exact Or.inl hz1E'
      · rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact Or.inl hz2E'
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
          have hi3 : 3 ≤ i.val := (Finset.mem_filter.mp hi).2
          by_cases hi4 : i.val = 4
          · right; refine ⟨cr ⟨3, by omega⟩, hcr_mem_E' ⟨3, by omega⟩ (Or.inl rfl), ?_⟩
            rw [hcr.2.2.2]; left; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · by_cases hi5 : i.val = 5
            · right; refine ⟨cr ⟨6, by omega⟩, hcr_mem_E' ⟨6, by omega⟩ (Or.inr (by dsimp; omega)), ?_⟩
              rw [hcr.2.2.2]; right; dsimp; rw [hi5, Nat.mod_eq_of_lt (by omega)]
            · exact Or.inl (hcr_mem_E' i (by omega))
    -- `E'` dominates `N_E` (every `y ∉ E` with a neighbor in `E`).
    have hE'_dom_NE : ∀ y : α, y ∉ E → (∃ u ∈ E, G.Adj u y) → ∃ w ∈ E', G.Adj w y := by
      intro y hyE ⟨u, huE, huy⟩
      by_cases hyC : y ∈ C
      · rw [← hC_eq] at hyC
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyC
        by_cases hi0 : i.val = 0
        · exact ⟨z1, hz1E', ((hz1_cr i).mpr (Or.inr (Or.inl hi0))).symm⟩
        · by_cases hi1 : i.val = 1
          · exact ⟨z1, hz1E', ((hz1_cr i).mpr (Or.inr (Or.inr hi1))).symm⟩
          · by_cases hi2 : i.val = 2
            · exact ⟨z2, hz2E', ((hz2_cr i).mpr (Or.inr (Or.inl hi2))).symm⟩
            · exact (hyE (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩)))).elim
      · -- `y ∉ C`: `y` is Type 1! If `u ∈ E'`, done; otherwise `u ∈ {cr 4, cr 5}`, so the 3-arc of `y`
        -- contains `cr 4` or `cr 5`, hence MUST also contain `cr 3` or `cr 6` (both in `E'`)!
        by_cases huE' : u ∈ E'
        · exact ⟨u, huE', huy⟩
        · have hu45 : u = cr ⟨4, by omega⟩ ∨ u = cr ⟨5, by omega⟩ := by
            rcases Finset.mem_insert.mp huE with rfl | h1
            · exact (huE' hz1E').elim
            · rcases Finset.mem_insert.mp h1 with rfl | h2
              · exact (huE' hz2E').elim
              · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h2
                have hi3 := (Finset.mem_filter.mp hi).2
                by_cases h4 : i.val = 4
                · exact Or.inl (congrArg cr (Fin.ext h4))
                · by_cases h5 : i.val = 5
                  · exact Or.inr (congrArg cr (Fin.ext h5))
                  · exact (huE' (hcr_mem_E' i (by omega))).elim
          -- Translate `pos y` into `cr`-coordinates: `py := ((pos y).val + L - s) % L`.
          let py : ℕ := ((pos y).val + L - s) % L
          have hy_cr : ∀ i : Fin L, G.Adj (cr i) y ↔
              i.val = (py + L - 1) % L ∨ i.val = py ∨ i.val = (py + 1) % L := by
            intro i
            dsimp [cr, rotCycle]
            rw [hpos_out y hyC]
            dsimp only
            have hpy_add : (py + s) % L = (pos y).val := by
              dsimp [py]; rw [Nat.mod_add_mod, show (pos y).val + L - s + s = (pos y).val + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (pos y).isLt]
            have h1 : (i.val + s) % L = ((pos y).val + L - 1) % L ↔ i.val = (py + L - 1) % L := by
              have hpyL : py < L := Nat.mod_lt _ hLpos
              have : ((py + L - 1) % L + s) % L = ((pos y).val + L - 1) % L := by
                rw [Nat.mod_add_mod, show py + L - 1 + s = (py + s) + (L - 1) by omega,
                    ← Nat.mod_add_mod (py + s) L (L - 1), hpy_add]
                congr 1; omega
              rw [← this]
              constructor
              · intro h
                have := Nat.ModEq.add_right_cancel' s (show i.val + s ≡ (py + L - 1) % L + s [MOD L] from h)
                simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt (Nat.mod_lt _ hLpos)] using this
              · intro h; rw [h]
            have h2 : (i.val + s) % L = (pos y).val ↔ i.val = py := by
              have hpyL : py < L := Nat.mod_lt _ hLpos
              rw [← hpy_add]
              constructor
              · intro h
                have := Nat.ModEq.add_right_cancel' s (show i.val + s ≡ py + s [MOD L] from h)
                simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt hpyL] using this
              · intro h; rw [h]
            have h3 : (i.val + s) % L = ((pos y).val + 1) % L ↔ i.val = (py + 1) % L := by
              have hpyL : py < L := Nat.mod_lt _ hLpos
              have : ((py + 1) % L + s) % L = ((pos y).val + 1) % L := by
                rw [Nat.mod_add_mod, show py + 1 + s = (py + s) + 1 by omega,
                    ← Nat.mod_add_mod (py + s) L 1, hpy_add]
              rw [← this]
              constructor
              · intro h
                have := Nat.ModEq.add_right_cancel' s (show i.val + s ≡ (py + 1) % L + s [MOD L] from h)
                simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt (Nat.mod_lt _ hLpos)] using this
              · intro h; rw [h]
            rw [h1, h2, h3]
          have hpyL : py < L := Nat.mod_lt _ hLpos
          -- From `u ∈ {cr 4, cr 5}` adjacent to `y`, `py ∈ {3, 4, 5, 6}`!
          -- If `py ∈ {3, 4}`, `cr 3 ~ y`; if `py ∈ {5, 6}`, `cr 6 ~ y`!
          have hpy_cases : py = 3 ∨ py = 4 ∨ py = 5 ∨ py = 6 := by
            rcases hu45 with rfl | rfl
            · have h4 := (hy_cr ⟨4, by omega⟩).mp huy; dsimp at h4
              rcases h4 with h | h | h
              · by_cases hp0 : py = 0
                · rw [hp0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h; omega
                · rw [show py + L - 1 = (py - 1) + L by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)] at h; omega
              · omega
              · by_cases hpl : py + 1 < L
                · rw [Nat.mod_eq_of_lt hpl] at h; omega
                · rw [show py + 1 = L by omega, Nat.mod_self] at h; omega
            · have h5 := (hy_cr ⟨5, by omega⟩).mp huy; dsimp at h5
              rcases h5 with h | h | h
              · by_cases hp0 : py = 0
                · rw [hp0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at h; omega
                · rw [show py + L - 1 = (py - 1) + L by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)] at h; omega
              · omega
              · by_cases hpl : py + 1 < L
                · rw [Nat.mod_eq_of_lt hpl] at h; omega
                · rw [show py + 1 = L by omega, Nat.mod_self] at h; omega
          rcases hpy_cases with h3 | h4 | h5 | h6
          · exact ⟨cr ⟨3, by omega⟩, hcr_mem_E' ⟨3, by omega⟩ (Or.inl rfl),
              (hy_cr ⟨3, by omega⟩).mpr (Or.inr (Or.inl (by dsimp; omega)))⟩
          · exact ⟨cr ⟨3, by omega⟩, hcr_mem_E' ⟨3, by omega⟩ (Or.inl rfl),
              (hy_cr ⟨3, by omega⟩).mpr (Or.inl (by dsimp; rw [h4, show 4 + L - 1 = 3 + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))⟩
          · exact ⟨cr ⟨6, by omega⟩, hcr_mem_E' ⟨6, by omega⟩ (Or.inr (by dsimp; omega)),
              (hy_cr ⟨6, by omega⟩).mpr (Or.inr (Or.inr (by dsimp; rw [h5, Nat.mod_eq_of_lt (by omega)])))⟩
          · exact ⟨cr ⟨6, by omega⟩, hcr_mem_E' ⟨6, by omega⟩ (Or.inr (by dsimp; omega)),
              (hy_cr ⟨6, by omega⟩).mpr (Or.inr (Or.inl (by dsimp; omega)))⟩
    exact two_removal G hG E E' hE'_sub (by omega) hE_bip hE'_conn hE'_ne hE'_dom_E hE'_dom_NE
  · -- Subcase C2: No two adjacent Type 1 vertices have centers at cyclic distance 2.
    -- Prove every edge `G.Adj a b` changes `pos` by at most 1 (mod `L`), so `Δ(G²) ≤ n - 3`, contradiction!
    exfalso
    let cycStep1 : Fin L → Fin L → Prop := fun i j =>
      i.val = j.val ∨ (i.val + 1) % L = j.val ∨ (j.val + 1) % L = i.val
    have hedge_step : ∀ a b : α, G.Adj a b → cycStep1 (pos a) (pos b) := by
      intro a b hab
      by_cases haC : a ∈ C <;> by_cases hbC : b ∈ C
      · obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp haC
        obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hbC
        rw [hpos_c, hpos_c]
        exact Or.inr ((hc.2.2.2 ia ib).mp hab)
      · obtain ⟨ia, _, rfl⟩ := Finset.mem_image.mp haC
        rw [hpos_c]
        have h := (hpos_out b hbC ia).mp hab
        rcases h with h | h | h
        · right; left
          rw [h, Nat.mod_add_mod, show (pos b).val + L - 1 + 1 = (pos b).val + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (pos b).isLt]
        · left; exact h
        · right; right; exact h.symm
      · obtain ⟨ib, _, rfl⟩ := Finset.mem_image.mp hbC
        rw [hpos_c]
        have h := (hpos_out a haC ib).mp hab.symm
        rcases h with h | h | h
        · right; right
          rw [h, Nat.mod_add_mod, show (pos a).val + L - 1 + 1 = (pos a).val + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (pos a).isLt]
        · left; exact h.symm
        · right; left; exact h.symm
      · -- Both `a, b ∉ C`: by claw-freeness on `{a; c (pos a - 1), c (pos a + 1), b}`,
        -- `b` must be adjacent to `c (pos a - 1)` or `c (pos a + 1)`, so `pos b` is within 2 of `pos a`;
        -- and distance 2 is ruled out by `hdist2_pair`!
        let pa := pos a
        let pb := pos b
        let am : Fin L := ⟨(pa.val + L - 1) % L, Nat.mod_lt _ hLpos⟩
        let ap : Fin L := ⟨(pa.val + 1) % L, Nat.mod_lt _ hLpos⟩
        have ham : G.Adj a (c am) := ((hpos_out a haC am).mpr (Or.inl rfl)).symm
        have hap : G.Adj a (c ap) := ((hpos_out a haC ap).mpr (Or.inr (Or.inr rfl))).symm
        have hnot_mp : ¬ G.Adj (c am) (c ap) := by
          rw [hc.2.2.2]; dsimp [am, ap]; push Not; constructor
          · intro h; rw [Nat.mod_add_mod, show pa.val + L - 1 + 1 = pa.val + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt pa.isLt] at h
            have hsub := Nat.ModEq.add_left_cancel' pa.val
              (show pa.val + 0 ≡ pa.val + 1 [MOD L] from by simpa [Nat.ModEq, Nat.mod_eq_of_lt pa.isLt] using h)
            simp only [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (show 1 < L by omega)] at hsub; omega
          · intro h; rw [Nat.mod_add_mod] at h
            have hsub := Nat.ModEq.add_left_cancel' pa.val
              (show pa.val + 2 ≡ pa.val + (L - 1) [MOD L] from by
                simpa [Nat.ModEq, show pa.val + 1 + 1 = pa.val + 2 by omega,
                       show pa.val + (L - 1) = pa.val + L - 1 by omega] using h)
            simp only [Nat.ModEq, Nat.mod_eq_of_lt (show 2 < L by omega),
                       Nat.mod_eq_of_lt (show L - 1 < L by omega)] at hsub; omega
        have hne_mp : c am ≠ c ap := fun h => by
          have h1 := congrArg Fin.val (hc.2.2.1 h); dsimp [am, ap] at h1
          have hsub := Nat.ModEq.add_left_cancel' pa.val
            (show pa.val + (L - 1) ≡ pa.val + 1 [MOD L] from by
              simpa [Nat.ModEq, show pa.val + (L - 1) = pa.val + L - 1 by omega] using h1)
          simp only [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < L by omega),
                     Nat.mod_eq_of_lt (show L - 1 < L by omega)] at hsub; omega
        have hne_mb : c am ≠ b := fun h => hbC (h ▸ Finset.mem_image.mpr ⟨am, Finset.mem_univ _, rfl⟩)
        have hne_pb : c ap ≠ b := fun h => hbC (h ▸ Finset.mem_image.mpr ⟨ap, Finset.mem_univ _, rfl⟩)
        have hhit : G.Adj (c am) b ∨ G.Adj (c ap) b := by
          rcases hcf a (c am) (c ap) b ham hap hab hne_mp hne_mb hne_pb with h | h | h
          · exact (hnot_mp h).elim
          · exact Or.inl h
          · exact Or.inr h
        have hnot_ab2 : (pa.val + 2) % L ≠ pb.val := fun h => hdist2_pair ⟨a, b, haC, hbC, hab, h⟩
        have hnot_ba2 : (pb.val + 2) % L ≠ pa.val := fun h => hdist2_pair ⟨b, a, hbC, haC, hab.symm, h⟩
        rcases hhit with h | h
        · rw [hpos_out b hbC am] at h; dsimp [am] at h
          rcases h with h1 | h2 | h3
          · left
            have hsub := Nat.ModEq.add_right_cancel' (L - 1)
              (show pa.val + (L - 1) ≡ pb.val + (L - 1) [MOD L] from by
                simpa [Nat.ModEq, show pa.val + (L - 1) = pa.val + L - 1 by omega,
                       show pb.val + (L - 1) = pb.val + L - 1 by omega] using h1)
            simpa [Nat.ModEq, Nat.mod_eq_of_lt pa.isLt, Nat.mod_eq_of_lt pb.isLt] using hsub
          · right; right
            rw [← h2, Nat.mod_add_mod, show pa.val + L - 1 + 1 = pa.val + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt pa.isLt]
          · exfalso; apply hnot_ba2
            have := congrArg (fun x => (x + 1) % L) h3
            rw [Nat.mod_add_mod, Nat.mod_add_mod,
                show pa.val + L - 1 + 1 = pa.val + L by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt pa.isLt, show pb.val + 1 + 1 = pb.val + 2 by omega] at this
            exact this.symm
        · rw [hpos_out b hbC ap] at h; dsimp [ap] at h
          rcases h with h1 | h2 | h3
          · exfalso; apply hnot_ab2
            have := congrArg (fun x => (x + 1) % L) h1
            rw [Nat.mod_add_mod, Nat.mod_add_mod,
                show pb.val + L - 1 + 1 = pb.val + L by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt pb.isLt, show pa.val + 1 + 1 = pa.val + 2 by omega] at this
            exact this
          · right; left; exact h2
          · left
            have hsub := Nat.ModEq.add_right_cancel' 1
              (show pa.val + 1 ≡ pb.val + 1 [MOD L] from h3)
            simpa [Nat.ModEq, Nat.mod_eq_of_lt pa.isLt, Nat.mod_eq_of_lt pb.isLt] using hsub
    -- Now for EVERY `x : α`, both `c ((pos x + 3) % L)` and `c ((pos x + 4) % L)` are distinct
    -- from `x` and from each other, and NOT adjacent to `x` in `graphSquare G`!
    have hdeg_le : ∀ x : α, (graphSquare G).degree x ≤ Fintype.card α - 3 := by
      intro x
      let px := (pos x).val
      let y1 := c ⟨(px + 3) % L, Nat.mod_lt _ hLpos⟩
      let y2 := c ⟨(px + 4) % L, Nat.mod_lt _ hLpos⟩
      have hnot_sq : ∀ k : ℕ, 3 ≤ k → k ≤ L - 3 →
          ¬ (graphSquare G).Adj x (c ⟨(px + k) % L, Nat.mod_lt _ hLpos⟩) ∧
          x ≠ c ⟨(px + k) % L, Nat.mod_lt _ hLpos⟩ := by
        intro k hk3 hkL
        let y := c ⟨(px + k) % L, Nat.mod_lt _ hLpos⟩
        have hpy : (pos y).val = (px + k) % L := by dsimp [y]; rw [hpos_c]
        have hne_xy : x ≠ y := by
          intro h; have hp := congrArg (fun u => (pos u).val) h
          rw [hpy] at hp
          have hsub := Nat.ModEq.add_left_cancel' px
            (show px + 0 ≡ px + k [MOD L] from by
              change (px + 0) % L = (px + k) % L
              rw [Nat.add_zero, Nat.mod_eq_of_lt (pos x).isLt]; exact hp)
          simp only [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (show k < L by omega)] at hsub; omega
        refine ⟨fun hsq => ?_, hne_xy⟩
        have hdiff_ne : ∀ d : ℕ, d ≤ 2 → (px + d) % L ≠ (px + k) % L ∧ (px + k + d) % L ≠ px := by
          intro d hd
          constructor
          · intro h
            have hsub := Nat.ModEq.add_left_cancel' px (show px + d ≡ px + k [MOD L] from h)
            simp only [Nat.ModEq, Nat.mod_eq_of_lt (show d < L by omega),
                       Nat.mod_eq_of_lt (show k < L by omega)] at hsub; omega
          · intro h
            have hsub := Nat.ModEq.add_left_cancel' px
              (show px + (k + d) ≡ px + 0 [MOD L] from by
                change (px + (k + d)) % L = (px + 0) % L
                rw [Nat.add_zero, Nat.mod_eq_of_lt (pos x).isLt, ← Nat.add_assoc]; exact h)
            simp only [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (show k + d < L by omega)] at hsub; omega
        have hsq_cases : G.Adj x y ∨ ∃ w : α, G.Adj x w ∧ G.Adj w y := by
          have hd2 : G.dist x y ≤ 2 := by
            unfold SimpleGraph.dist
            exact ENat.toNat_le_of_le_natCast hsq.2
          obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
          match p with
          | .nil => exact (hne_xy rfl).elim
          | .cons h1 .nil => exact Or.inl h1
          | .cons h1 (.cons h2 .nil) => exact Or.inr ⟨_, h1, h2⟩
          | .cons _ (.cons _ (.cons _ q)) => simp only [SimpleGraph.Walk.length_cons] at hp; omega
        rcases hsq_cases with h1 | ⟨w, hxw, hwy⟩
        · have hs := hedge_step x y h1; dsimp only [cycStep1] at hs; rw [hpy] at hs
          rcases hs with h | h | h
          · exact (hdiff_ne 0 (by omega)).1 (by rw [Nat.add_zero, Nat.mod_eq_of_lt (pos x).isLt]; exact h)
          · exact (hdiff_ne 1 (by omega)).1 h
          · exact (hdiff_ne 1 (by omega)).2 (by rw [Nat.mod_add_mod] at h; exact h)
        · have hs1 := hedge_step x w hxw
          have hs2 := hedge_step w y hwy
          dsimp only [cycStep1] at hs1 hs2
          rw [hpy] at hs2
          -- Combining two steps of `≤ 1` gives difference `∈ {0, ±1, ±2}` (mod `L`), contradicting `hdiff_ne`!
          rcases hs1 with h1 | h1 | h1 <;> rcases hs2 with h2 | h2 | h2
          · exact (hdiff_ne 0 (by omega)).1 (by rw [Nat.add_zero, Nat.mod_eq_of_lt (pos x).isLt, h1, h2])
          · exact (hdiff_ne 1 (by omega)).1 (by change ((pos x).val + 1) % L = (px + k) % L; rw [h1]; exact h2)
          · exact (hdiff_ne 1 (by omega)).2 (by rw [Nat.mod_add_mod] at h2; change (px + k + 1) % L = (pos x).val; rw [h1]; exact h2)
          · exact (hdiff_ne 1 (by omega)).1 (by rw [h1, h2])
          · exact (hdiff_ne 2 (by omega)).1 (by
              have : (px + 2) % L = ((pos w).val + 1) % L := by
                rw [← h1, Nat.mod_add_mod, show px + 1 + 1 = px + 2 by omega]
              rw [this]; exact h2)
          · exact (hdiff_ne 0 (by omega)).1 (by
              rw [← h1] at h2
              have hsub := Nat.ModEq.add_right_cancel' 1
                (show (px + k) % L + 1 ≡ px + 1 [MOD L] from h2)
              simp only [Nat.ModEq, Nat.mod_mod] at hsub
              simpa [Nat.mod_eq_of_lt (pos x).isLt] using hsub.symm)
          · exact (hdiff_ne 1 (by omega)).2 (by
              have h1' : ((pos w).val + 1) % L = px := h1
              rw [h2, Nat.mod_add_mod] at h1'
              exact h1')
          · exact (hdiff_ne 0 (by omega)).1 (by
              rw [Nat.add_zero, Nat.mod_eq_of_lt (pos x).isLt]
              exact h1.symm.trans h2)
          · exact (hdiff_ne 2 (by omega)).2 (by
              have := congrArg (fun u => (u + 1) % L) h2
              rw [Nat.mod_add_mod, show (px + k) % L + 1 + 1 = (px + k) % L + 2 by omega,
                  Nat.mod_add_mod, h1] at this
              exact this)
      have h1 := hnot_sq 3 (by omega) (by omega)
      have h2 := hnot_sq 4 (by omega) (by omega)
      have hy12 : y1 ≠ y2 := fun h => by
        have hval := congrArg Fin.val (hc.2.2.1 h); dsimp at hval
        have hsub := Nat.ModEq.add_left_cancel' px (show px + 3 ≡ px + 4 [MOD L] from hval)
        simp only [Nat.ModEq, Nat.mod_eq_of_lt (show 3 < L by omega),
                   Nat.mod_eq_of_lt (show 4 < L by omega)] at hsub; omega
      have hsub : (graphSquare G).neighborFinset x ⊆ Finset.univ \ {x, y1, y2} := by
        intro u hu
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or]
        exact ⟨hadj.ne.symm, fun h => h1.1 (by dsimp [y1] at h; rwa [← h]), fun h => h2.1 (by dsimp [y2] at h; rwa [← h])⟩
      have h3card : ({x, y1, y2} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1.2, h2.2⟩),
            Finset.card_insert_of_notMem (by simp [hy12]), Finset.card_singleton]
      have hle := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, h3card] at hle
      exact hle
    have hmax_le : (graphSquare G).maxDegree ≤ Fintype.card α - 3 := by
      obtain ⟨x, hx⟩ := (graphSquare G).exists_maximal_degree_vertex
      rw [hx]; exact hdeg_le x
    have hcard7 : 7 ≤ Fintype.card α := by
      have hle := Finset.card_le_univ C
      rw [Finset.card_image_of_injective _ hc.2.2.1, Finset.card_univ, Fintype.card_fin] at hle
      omega
    omega

/-- Theorem (`residual_three`):
For every finite connected graph `G` with `rad(G) = 3` and `Δ(G²) = n - 2`,
`connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G`. -/
theorem residual_three [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) (hr3 : G.radius.toNat = 3)
    (hdeg2 : (graphSquare G).maxDegree + 3 = Fintype.card α + 1) :
    connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G := by
  classical
  -- Step 1: If `G` has an induced claw `K_{1,3}`, `claw_lemma` finishes immediately!
  by_cases hcf : IsClawFree G
  · -- Step 2: Reduce to an induced odd cycle `C_L` (`L ≥ 5`, odd).
    rcases exists_induced_odd_cycle_or_done G hG hcf hr3 with hdone | ⟨L, c, hc, hb, hmax⟩
    · exact hdone
    · -- Step 3: `L = 5` is impossible (`ecc(c 0) ≤ 2`), so `7 ≤ L`.
      have hL7 : 7 ≤ L := odd_cycle_len_ge_seven G hG hcf hr3 hc hmax
      have hLpos : 0 < L := by omega
      let C : Finset α := Finset.univ.image c
      -- Step 4: Check if there exists a Type 2 vertex `z1 ∉ C`.
      by_cases hex2 : ∃ z1 : α, z1 ∉ C ∧ ∃ s : ℕ, ∀ i : Fin L, G.Adj (c i) z1 ↔
          i.val = s % L ∨ i.val = (s + 1) % L ∨ i.val = (s + 2) % L ∨ i.val = (s + 3) % L
      · obtain ⟨z1, hz1C, s, hz1⟩ := hex2
        -- Rotate `c` by `(s + 1) % L` so `{s, s+1, s+2, s+3}` becomes `{L-1, 0, 1, 2}`!
        let cr := rotCycle hLpos c (s + 1)
        have hcr := hasInducedOddCycle_rot G hc (s + 1)
        have hC_eq : Finset.univ.image cr = C := by
          ext x; simp only [C, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact ⟨⟨(i.val + (s + 1)) % L, Nat.mod_lt _ hLpos⟩, rfl⟩
          · rintro ⟨i, rfl⟩
            refine ⟨⟨(i.val + L - (s + 1) % L) % L, Nat.mod_lt _ hLpos⟩, ?_⟩
            dsimp [cr, rotCycle]; congr 1; apply Fin.ext; dsimp
            rw [Nat.mod_add_mod, ← Nat.add_mod_mod _ (s + 1) L]
            have : (i.val + L - (s + 1) % L + (s + 1) % L) % L = i.val := by
              rw [show i.val + L - (s + 1) % L + (s + 1) % L = i.val + L by
                have := Nat.mod_lt (s + 1) hLpos; omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
            simpa [Nat.add_assoc] using this
        refine type2_done G hG hcf hr3 hcr hL7 hb hmax z1 (by rwa [hC_eq]) (fun i => ?_)
        dsimp [cr, rotCycle]
        rw [hz1]; dsimp only
        have hk : ∀ t : ℕ, t < L → ((i.val + (s + 1)) % L = (s + t) % L ↔ i.val = (t + L - 1) % L) := by
          intro t ht
          constructor
          · intro h
            have h1 : (i.val + 1 + s) % L = (t + s) % L := by
              simpa [show i.val + (s + 1) = i.val + 1 + s by omega, Nat.add_comm] using h
            have h2 := Nat.ModEq.add_right_cancel' s (show (i.val + 1) + s ≡ t + s [MOD L] from h1)
            have h3 : (i.val + 1 + (L - 1)) % L = (t + (L - 1)) % L := by
              rw [Nat.add_mod, h2, ← Nat.add_mod]
            rw [show i.val + 1 + (L - 1) = i.val + L by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt i.isLt, show t + (L - 1) = t + L - 1 by omega] at h3
            exact h3
          · intro h
            rw [h, Nat.mod_add_mod, show t + L - 1 + (s + 1) = (s + t) + L by omega, Nat.add_mod_right]
        rw [show s % L = (s + 0) % L by simp, hk 0 (by omega), hk 1 (by omega), hk 2 (by omega), hk 3 (by omega)]
        simp [Nat.mod_eq_of_lt (show L - 1 < L by omega),
              show 1 + L - 1 = L by omega, Nat.mod_self,
              show 2 + L - 1 = 1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show 1 < L by omega),
              show 3 + L - 1 = 2 + L by omega, Nat.mod_eq_of_lt (show 2 < L by omega)]
      · -- Step 5: Check if there exists a Type 3 vertex `u ∉ C`.
        by_cases hex3 : ∃ u : α, u ∉ C ∧ ∃ s j : ℕ, 3 ≤ j ∧ j ≤ L - 3 ∧
            ∀ i : Fin L, G.Adj (c i) u ↔
              i.val = s % L ∨ i.val = (s + 1) % L ∨ i.val = (s + j) % L ∨ i.val = (s + j + 1) % L
        · obtain ⟨u, huC, s, j, hj3, hjL, hu⟩ := hex3
          let cr := rotCycle hLpos c s
          have hcr := hasInducedOddCycle_rot G hc s
          have hC_eq : Finset.univ.image cr = C := by
            ext x; simp only [C, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩; exact ⟨⟨(i.val + s) % L, Nat.mod_lt _ hLpos⟩, rfl⟩
            · rintro ⟨i, rfl⟩
              refine ⟨⟨(i.val + L - s % L) % L, Nat.mod_lt _ hLpos⟩, ?_⟩
              dsimp [cr, rotCycle]; congr 1; apply Fin.ext; dsimp
              rw [Nat.mod_add_mod, ← Nat.add_mod_mod _ s L]
              have : (i.val + L - s % L + s % L) % L = i.val := by
                rw [show i.val + L - s % L + s % L = i.val + L by have := Nat.mod_lt s hLpos; omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
              simpa [Nat.add_assoc] using this
          refine type3_done G hG hcf hr3 hcr hL7 hb hmax u (by rwa [hC_eq]) j hj3 hjL (fun i => ?_)
          dsimp [cr, rotCycle]
          rw [hu]; dsimp only
          have hk : ∀ t : ℕ, t < L → ((i.val + s) % L = (s + t) % L ↔ i.val = t) := by
            intro t ht; constructor
            · intro h
              have := Nat.ModEq.add_right_cancel' s (show i.val + s ≡ t + s [MOD L] from by
                simpa [Nat.ModEq, Nat.add_comm] using h)
              simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt ht] using this
            · intro h; rw [h, Nat.add_comm]
          rw [show s % L = (s + 0) % L by simp, show s + j + 1 = s + (j + 1) by omega,
              hk 0 (by omega), hk 1 (by omega), hk j (by omega), hk (j + 1) (by omega)]
        · -- Step 6: Every `z ∉ C` is Type 1!
          have hall1 : ∀ z : α, z ∉ C →
              ∃ p : Fin L, ∀ i : Fin L, G.Adj (c i) z ↔
                i.val = (p.val + L - 1) % L ∨ i.val = p.val ∨ i.val = (p.val + 1) % L := by
            intro z hzC
            rcases cycle_nb_classify G hG hcf hc hL7 hmax z hzC with ⟨s, hs⟩ | h2 | h3
            · refine ⟨⟨(s + 1) % L, Nat.mod_lt _ hLpos⟩, fun i => ?_⟩
              rw [hs i]; dsimp only
              have hm1 : ((s + 1) % L + L - 1) % L = s % L := by
                have h1 : (s + 1) % L + L - 1 = (s + 1) % L + (L - 1) := by omega
                rw [h1, Nat.mod_add_mod, show s + 1 + (L - 1) = s + L by omega, Nat.add_mod_right]
              have hm3 : ((s + 1) % L + 1) % L = (s + 2) % L := by
                rw [Nat.mod_add_mod, show s + 1 + 1 = s + 2 by omega]
              rw [hm1, hm3]
            · exact (hex2 ⟨z, hzC, h2⟩).elim
            · exact (hex3 ⟨z, hzC, h3⟩).elim
          exact pure_type1_done G hG hcf hdeg2 hc hL7 hall1
  · -- Not claw-free: extract an induced claw `K_{1,3}` and apply `claw_lemma`!
    unfold IsClawFree at hcf
    push Not at hcf
    obtain ⟨v, a, b, c, hva, hvb, hvc, hab_ne, hac_ne, hbc_ne, hab, hac, hbc⟩ := hcf
    exact claw_lemma G hG v a b c hva hvb hvc hab hac hbc hab_ne hac_ne hbc_ne

/-- **COMPLETE, UNCONDITIONAL PROOF OF WOWII CONJECTURE 183!**
For every finite connected nontrivial graph `G`:
`Δ(G²) + 2 * rad(G²) ≤ L_s(G) + b(G)`. -/
theorem conjecture183 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) :
    open scoped Classical in
    ((graphSquare G).maxDegree : ℝ) + 2 * (graphSquare G).radius.toNat ≤ Ls G + b G := by
  classical
  by_cases hr3 : G.radius.toNat = 3
  · by_cases hres : 3 ≤ G.radius.toNat ∧ G.radius.toNat % 2 = 1 ∧
        (graphSquare G).maxDegree + G.radius.toNat = Fintype.card α + 1
    · have h3 : 3 ≤ Fintype.card α := by
        obtain ⟨u, v, huv⟩ := exists_pair_ne α
        obtain ⟨p⟩ := hG u v
        have hadj : ∃ w : α, G.Adj u w := by
          cases p with
          | nil => exact (huv rfl).elim
          | cons h _ => exact ⟨_, h⟩
        obtain ⟨w, huw⟩ := hadj
        have hdeg_pos : 1 ≤ (graphSquare G).maxDegree := by
          have h1 : 1 ≤ (graphSquare G).degree u := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr (adj_imp_graphSquare_adj G huw)⟩
          exact h1.trans ((graphSquare G).degree_le_maxDegree u)
        have h2 := hres.2.2
        omega
      have hF1 := Ls_add_connDomNumber_eq G hG h3
      have hR := radius_graphSquare hG
      have hdeg2 : (graphSquare G).maxDegree + 3 = Fintype.card α + 1 := by
        have := hres.2.2; omega
      have hB : connDomNumber G + 2 ≤ largestInducedBipartiteSubgraphSize G :=
        residual_three G hG hr3 hdeg2
      have hnat : (graphSquare G).maxDegree + 2 * (graphSquare G).radius.toNat ≤ Fintype.card α + 2 := by
        rw [hR]; omega
      have hnat_r : ((graphSquare G).maxDegree : ℝ) + 2 * ((graphSquare G).radius.toNat : ℝ) ≤
          (Fintype.card α : ℝ) + 2 := by exact_mod_cast hnat
      have hB_r : (connDomNumber G : ℝ) + 2 ≤ b G := by unfold b; exact_mod_cast hB
      linarith
    · exact conjecture183_nonresidual G hG hres
  · exact conjecture183_of_radius_ne_three G hG hr3

end ResidualThreeAndMain

end WrittenOnTheWallII.GraphConjecture183
