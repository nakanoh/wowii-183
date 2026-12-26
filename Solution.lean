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
# Written on the Wall II - Conjecture 183 (Non-Residual Case & Reduction) — Solution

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



/-- Full proof of WOWII Conjecture 183 for every finite simple connected graph outside the
residual case (`rad(G)` odd, `rad(G) ≥ 3`, and `Δ(G²) + rad(G) = n + 1`). -/
theorem conjecture183.variants.nonResidual {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hnonres : ¬ (3 ≤ G.radius.toNat ∧ G.radius.toNat % 2 = 1 ∧
      (open scoped Classical in (graphSquare G).maxDegree + G.radius.toNat = Fintype.card α + 1))) :
    open scoped Classical in
    ((graphSquare G).maxDegree : ℝ) + 2 * (graphSquare G).radius.toNat ≤ Ls G + b G :=
  conjecture183_nonresidual G hG hnonres

end WrittenOnTheWallII.GraphConjecture183
