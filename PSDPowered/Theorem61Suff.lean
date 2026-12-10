/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.TreeCoupling
public import PSDPowered.TrianglePiece
public import PSDPowered.Gluing
public import PSDPowered.PolyFace

/-!
# Theorem 6.1 (Paper III): the system (6.1) and its sufficiency

Every member of a tree-like cover `l` of the edges is triangle-free or a triangle. The system
(6.1) (`PSDPowered.System61`) has edge variables `p_e ≥ 0`, and for each triangle member a scalar
`λ_B ≥ 0` and a symmetric matrix `W_B` (only its `B × B` block is used) with diagonal `λ_B`:

* on a triangle-free member, `(p_e)_{e ∈ E(B)}` lies in the matching polytope of `G[B]` (convex
  hull of the incidence vectors of matchings; `PSDPowered.blockGraph` is `G[B]` on the vertex
  type `V`);
* on a triangle member, `W_B ⪰ 0`, `(W_B)_{ii} = λ_B`, `λ_B + ∑_{e ∈ E(B)} p_e ≤ 1`;
* at every vertex, `∑_{e ∋ v} p_e + ∑_{B triangle, v ∈ B} λ_B ≤ 1`;
* `x_e = p_e + ∑_{B triangle, e ⊆ B} (λ_B + (W_B)_e)/2`.

`PSDPowered.system61_sufficient`: a solution gives `x ∈ H₂(G)`, through the tree coupling
(`PSDPowered.tree_coupling`) of block states: matchings on the triangle-free members
(`PSDPowered.matching_state`, from Paper II's realization of matchings), and edge, full-triangle
(Proposition 2.2, homogeneous form) and empty states on the triangle members.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Induced graphs on `V` and edge sums -/

/-- `G[B]`, as a graph on the vertex type `V` (vertices outside `B` isolated). -/
def blockGraph (G : SimpleGraph V) (B : Finset V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ i ∈ B ∧ j ∈ B
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem blockGraph_adj {G : SimpleGraph V} {B : Finset V} {i j : V} :
    (blockGraph G B).Adj i j ↔ G.Adj i j ∧ i ∈ B ∧ j ∈ B := Iff.rfl

instance (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    DecidableRel (blockGraph G B).Adj :=
  fun _ _ => decidable_of_iff _ blockGraph_adj.symm

theorem blockGraph_le (G : SimpleGraph V) (B : Finset V) : blockGraph G B ≤ G :=
  fun _ _ h => (blockGraph_adj.1 h).1

/-- The edge `ij` of `G`. -/
def eIdx (G : SimpleGraph V) {i j : V} (h : G.Adj i j) : G.edgeSet := ⟨s(i, j), G.mem_edgeSet.2 h⟩

theorem eIdx_symm (G : SimpleGraph V) {i j : V} (h : G.Adj i j) : eIdx G h.symm = eIdx G h :=
  Subtype.ext Sym2.eq_swap

/-- An edge vector of `G` read on the edges of `G[B]`. -/
def toBlock (G : SimpleGraph V) (B : Finset V) (p : G.edgeSet → ℝ) :
    (blockGraph G B).edgeSet → ℝ :=
  fun e => p ⟨e.1, SimpleGraph.edgeSet_mono (blockGraph_le G B) e.2⟩

/-- `G[B]` has no triangle. -/
def TriFree (G : SimpleGraph V) (B : Finset V) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, G.Adj a b → G.Adj b c → ¬ G.Adj c a

/-- `B` is the vertex set of a triangle of `G`. -/
def IsTriSet (G : SimpleGraph V) (B : Finset V) : Prop :=
  ∃ a b c : V, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ B = {a, b, c}

theorem not_triFree_of_isTriSet {G : SimpleGraph V} {B : Finset V} (h : IsTriSet G B) :
    ¬ TriFree G B := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := h
  intro hT
  exact hT a (by simp) b (by simp) c (by simp) hab hbc hac.symm

/-- `∑_{e ∋ v} p_e`. -/
def deg (G : SimpleGraph V) [DecidableRel G.Adj] (p : G.edgeSet → ℝ) (v : V) : ℝ :=
  ∑ w, if h : G.Adj v w then p (eIdx G h) else 0

/-- `∑_{e ∋ v, e ⊆ B} p_e`. -/
def degIn (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (p : G.edgeSet → ℝ) (v : V) :
    ℝ :=
  ∑ w, if h : G.Adj v w then (if v ∈ B ∧ w ∈ B then p (eIdx G h) else 0) else 0

/-- `∑_{e ∈ E(G[B])} p_e` (each edge counted from both ends, then halved). -/
def edgeMass (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (p : G.edgeSet → ℝ) : ℝ :=
  (∑ v, degIn G B p v) / 2

open Classical in
/-- The term `λ_B` of a triangle member `B ∋ v` (zero otherwise). -/
def triLam (G : SimpleGraph V) (l : List (Finset V)) (lam : Fin l.length → ℝ) (v : V)
    (k : Fin l.length) : ℝ :=
  if IsTriSet G (blk l k) ∧ v ∈ blk l k then lam k else 0

open Classical in
/-- The term `(λ_B + (W_B)_{ij})/2` of a triangle member `B ⊇ {i, j}` (zero otherwise). -/
def triW (G : SimpleGraph V) (l : List (Finset V)) (lam : Fin l.length → ℝ)
    (W : Fin l.length → Matrix V V ℝ) (i j : V) (k : Fin l.length) : ℝ :=
  if IsTriSet G (blk l k) ∧ i ∈ blk l k ∧ j ∈ blk l k then (lam k + W k i j) / 2 else 0

/-- **The system (6.1)** for a cover `l` whose members are triangle-free or triangles. -/
def System61 (G : SimpleGraph V) [DecidableRel G.Adj] (l : List (Finset V))
    (x : G.edgeSet → ℝ) : Prop :=
  ∃ (p : G.edgeSet → ℝ) (lam : Fin l.length → ℝ) (W : Fin l.length → Matrix V V ℝ),
    (∀ e, 0 ≤ p e) ∧
    (∀ k : Fin l.length, TriFree G (blk l k) →
      toBlock G (blk l k) p ∈
        convexHull ℝ (MatchingPolytope.matchingVectors (blockGraph G (blk l k)))) ∧
    (∀ k : Fin l.length, IsTriSet G (blk l k) →
      0 ≤ lam k ∧ (∀ i ∈ blk l k, W k i i = lam k) ∧
      (∀ i ∈ blk l k, ∀ j ∈ blk l k, W k i j = W k j i) ∧
      (∀ y : V → ℝ, 0 ≤ ∑ i ∈ blk l k, ∑ j ∈ blk l k, y i * W k i j * y j) ∧
      lam k + edgeMass G (blk l k) p ≤ 1) ∧
    (∀ v, deg G p v + ∑ k, triLam G l lam v k ≤ 1) ∧
    ∀ i j (h : G.Adj i j), x (eIdx G h) = p (eIdx G h) + ∑ k, triW G l lam W i j k

/-! ## Edges lie in exactly one member -/

theorem unique_blk {G : SimpleGraph V} {l : List (Finset V)} (hl : TreeLike l)
    (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B) {i j : V} (h : G.Adj i j) :
    ∃ k : Fin l.length, i ∈ blk l k ∧ j ∈ blk l k ∧
      ∀ k' : Fin l.length, i ∈ blk l k' → j ∈ blk l k' → k' = k := by
  obtain ⟨B, hB, hi, hj⟩ := hcov i j h
  obtain ⟨k, hk, rfl⟩ := exists_blk_of_mem hB
  refine ⟨⟨k, hk⟩, hi, hj, fun k' hi' hj' => ?_⟩
  by_contra hne
  have hne' : (k' : ℕ) ≠ k := fun h' => hne (Fin.ext h')
  have := treeLike_inter_card_le_one hl k'.2 hk hne'
  have h2 : ({i, j} : Finset V) ⊆ blk l k' ∩ blk l k := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Finset.mem_inter.2 ⟨hi', hi⟩
    · exact Finset.mem_inter.2 ⟨hj', hj⟩
  have := (Finset.card_le_card h2).trans this
  rw [Finset.card_pair (G.ne_of_adj h)] at this
  omega

theorem sum_unique_blk {G : SimpleGraph V} {l : List (Finset V)} (hl : TreeLike l)
    (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B) {i j : V} (h : G.Adj i j)
    (f : Fin l.length → ℝ) (hf : ∀ k : Fin l.length, ¬ (i ∈ blk l k ∧ j ∈ blk l k) → f k = 0) :
    ∃ k : Fin l.length, i ∈ blk l k ∧ j ∈ blk l k ∧ ∑ k', f k' = f k := by
  obtain ⟨k, hi, hj, hu⟩ := unique_blk hl hcov h
  refine ⟨k, hi, hj, Finset.sum_eq_single k (fun k' _ hk' => hf k' fun ⟨h1, h2⟩ =>
    hk' (hu k' h1 h2)) (by simp)⟩

theorem deg_eq_sum_degIn {G : SimpleGraph V} [DecidableRel G.Adj] {l : List (Finset V)}
    (hl : TreeLike l) (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B) (p : G.edgeSet → ℝ)
    (v : V) : deg G p v = ∑ k : Fin l.length, degIn G (blk l k) p v := by
  unfold deg degIn
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : G.Adj v w
  · simp only [dif_pos h]
    obtain ⟨k, hv, hw, hk⟩ := sum_unique_blk hl hcov h
      (fun k => if v ∈ blk l k ∧ w ∈ blk l k then p (eIdx G h) else 0)
      (fun k hk => if_neg hk)
    rw [hk, if_pos ⟨hv, hw⟩]
  · simp [dif_neg h]

/-! ## Block states from matchings (Paper II) -/

/-- An edge vector of `G[B]`, extended by zero to the edges of `G`. -/
def extB (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (q : (blockGraph G B).edgeSet → ℝ) :
    G.edgeSet → ℝ :=
  fun e => if h : (e : Sym2 V) ∈ (blockGraph G B).edgeSet then q ⟨e.1, h⟩ else 0

/-- The vertex occupancy `∑_{e ∋ v} q_e` of an edge vector of `G[B]`. -/
def occB (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (q : (blockGraph G B).edgeSet → ℝ) (v : V) : ℝ :=
  ∑ w, if h : (blockGraph G B).Adj v w then q (eIdx _ h) else 0

/-- Edge vectors of `G[B]` as averaged states: the edge part and the vertex occupancy. -/
def phiB (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    ((blockGraph G B).edgeSet → ℝ) →ₗ[ℝ] StateSpace G where
  toFun q := (extB G B q, occB G B q)
  map_add' q q' := by
    refine Prod.ext (funext fun e => ?_) (funext fun v => ?_)
    · show extB G B (q + q') e = extB G B q e + extB G B q' e
      unfold extB; split_ifs <;> simp
    · show occB G B (q + q') v = occB G B q v + occB G B q' v
      unfold occB; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_; split_ifs <;> simp
  map_smul' c q := by
    refine Prod.ext (funext fun e => ?_) (funext fun v => ?_)
    · show extB G B (c • q) e = c * extB G B q e
      unfold extB; split_ifs <;> simp
    · show occB G B (c • q) v = c * occB G B q v
      unfold occB; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_; split_ifs <;> simp

open Classical in
theorem occB_incidence (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    {M : (blockGraph G B).Subgraph} (hM : M.IsMatching) (v : V) :
    occB G B (MatchingPolytope.incidence (blockGraph G B) M) v =
      ind (Finset.univ.filter (· ∈ M.verts)) v := by
  classical
  unfold occB ind
  have hterm : ∀ w, (if h : (blockGraph G B).Adj v w then
      MatchingPolytope.incidence (blockGraph G B) M (eIdx _ h) else 0) =
      if M.Adj v w then 1 else 0 := by
    intro w
    by_cases h : (blockGraph G B).Adj v w
    · rw [dif_pos h]
      simp only [MatchingPolytope.incidence, eIdx, SimpleGraph.Subgraph.mem_edgeSet]
    · rw [dif_neg h, if_neg (fun h' => h (M.adj_sub h'))]
  simp only [hterm]
  by_cases hv : v ∈ M.verts
  · obtain ⟨w, hw, huniq⟩ := hM hv
    rw [Finset.sum_eq_single w (fun w' _ hw' => if_neg (fun h => hw' (huniq w' h)))
      (by simp), if_pos hw]
    simp [hv]
  · rw [Finset.sum_eq_zero (fun w _ => if_neg (fun h => hv (M.edge_vert h)))]
    simp [hv]

/-- A matching of `G[B]` is a state of `B` (Paper II realizes matchings by Gram vectors). -/
theorem matching_state (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    {M : (blockGraph G B).Subgraph} (hM : M.IsMatching) :
    phiB G B (MatchingPolytope.incidence (blockGraph G B) M) ∈ states G B := by
  classical
  set S : Finset V := Finset.univ.filter (· ∈ M.verts)
  have hx : MatchingPolytope.incidence (blockGraph G B) M ∈ powerImage (blockGraph G B) 2 := by
    rw [← powerVectors_eq]
    exact PSDEdmonds.matchingVectors_subset_powerVectors _ 2 two_pos ⟨M, hM, rfl⟩
  obtain ⟨A, hA, hxA⟩ := hx
  refine ⟨S, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, hw, -⟩ := hM (Finset.mem_filter.1 hv).2
    exact (blockGraph_adj.1 (M.adj_sub hw)).2.1
  · refine ⟨A, ⟨hA.1, hA.2.1, fun i j h => hA.2.2 i j (fun h' => h (blockGraph_adj.1 h').1)⟩,
      fun i j hij => ?_,
      fun i j h => ?_⟩
    · by_cases hb : (blockGraph G B).Adj i j
      · have h1 := hxA i j hb
        have hpos : (0 : ℝ) < |A i j| ^ (2 : ℝ) := Real.rpow_pos_of_pos (abs_pos.2 hij) _
        have hMij : M.Adj i j := by
          by_contra hn
          have h0 : MatchingPolytope.incidence (blockGraph G B) M
              ⟨s(i, j), (blockGraph G B).mem_edgeSet.2 hb⟩ = 0 := by
            simp [MatchingPolytope.incidence, hn]
          rw [h0] at h1
          linarith
        exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, M.edge_vert hMij⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, M.edge_vert hMij.symm⟩⟩
      · exact absurd (hA.2.2 i j hb) hij
    · show extB G B _ ⟨s(i, j), G.mem_edgeSet.2 h⟩ = |A i j| ^ (2 : ℝ)
      by_cases hb : (blockGraph G B).Adj i j
      · unfold extB
        rw [dif_pos ((blockGraph G B).mem_edgeSet.2 hb)]
        exact hxA i j hb
      · unfold extB
        rw [dif_neg (fun h' => hb ((blockGraph G B).mem_edgeSet.1 h')), hA.2.2 i j hb]
        simp
  · funext v
    exact occB_incidence G B hM v

theorem noTriangle_blockGraph {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V}
    (hT : TriFree G B) : PSDEdmonds.NoTriangle (blockGraph G B) :=
  fun i j k hij hjk hki => by
    rw [blockGraph_adj] at hij hjk hki
    exact hT i hij.2.1 j hij.2.2 k hjk.2.2 hij.1 hjk.1 hki.1

/-- **Paper II + Edmonds**: on a triangle-free graph, `Q₂ ⊆ P_M`. -/
theorem powerImage_two_subset_matching (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (hT : PSDEdmonds.NoTriangle G') :
    powerImage G' 2 ⊆ convexHull ℝ (MatchingPolytope.matchingVectors G') := by
  have h := (PSDEdmonds.power_convexHull_classification G' 2 two_pos).2
    (by rw [if_pos le_rfl]; exact hT)
  rw [powerVectors_eq, ← MatchingPolytope.edmonds_matching_polytope] at h
  rw [← h]
  exact subset_convexHull ℝ _

theorem toBlock_mem_powerImage {G : SimpleGraph V} {B S : Finset V} (hSB : S ⊆ B)
    {y : G.edgeSet → ℝ} (hy : y ∈ localImage G 2 S) :
    toBlock G B y ∈ powerImage (blockGraph G B) 2 := by
  obtain ⟨A, hA, hsupp, hyA⟩ := hy
  refine ⟨A, ⟨hA.1, hA.2.1, fun i j h => ?_⟩, fun i j h => hyA i j (blockGraph_adj.1 h).1⟩
  by_cases hG : G.Adj i j
  · by_contra hne
    exact h (blockGraph_adj.2 ⟨hG, hSB (hsupp i j hne).1, hSB (hsupp i j hne).2⟩)
  · exact hA.2.2 i j hG

theorem degIn_eq_occB (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (p : G.edgeSet → ℝ) (v : V) : degIn G B p v = occB G B (toBlock G B p) v := by
  unfold degIn occB
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : G.Adj v w
  · by_cases hB : v ∈ B ∧ w ∈ B
    · rw [dif_pos h, if_pos hB, dif_pos (blockGraph_adj.2 ⟨h, hB⟩)]; rfl
    · rw [dif_pos h, if_neg hB, dif_neg (fun h' => hB (blockGraph_adj.1 h').2)]
  · rw [dif_neg h, dif_neg (fun h' => h (blockGraph_adj.1 h').1)]

/-- The occupancy of an averaged matching is at most one. -/
theorem occB_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    {q : (blockGraph G B).edgeSet → ℝ}
    (hq : q ∈ convexHull ℝ (MatchingPolytope.matchingVectors (blockGraph G B))) (v : V) :
    occB G B q v ≤ 1 := by
  set ψ : ((blockGraph G B).edgeSet → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj v).comp ((LinearMap.snd ℝ _ _).comp (phiB G B))
  have hψ : ∀ q, ψ q = occB G B q v := fun q => rfl
  have hsub : convexHull ℝ (MatchingPolytope.matchingVectors (blockGraph G B)) ⊆ {q | ψ q ≤ 1} := by
    refine convexHull_min ?_ (convex_halfSpace_le ψ.isLinear 1)
    rintro _ ⟨M, hM, rfl⟩
    simp only [Set.mem_setOf_eq, hψ, occB_incidence G B hM, ind]
    split_ifs <;> norm_num
  have := hsub hq
  rwa [Set.mem_setOf_eq, hψ] at this

/-- **Degree bound** for a local squared image of a triangle-free set (via Paper II). -/
theorem degIn_le_one {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} (hT : TriFree G S)
    {y : G.edgeSet → ℝ} (hy : y ∈ localImage G 2 S) (v : V) : degIn G S y v ≤ 1 := by
  rw [degIn_eq_occB]
  exact occB_le_one G S (powerImage_two_subset_matching _ (noTriangle_blockGraph hT)
    (toBlock_mem_powerImage subset_rfl hy)) v

/-! ## Triangle states -/

theorem eIdx_ne {G : SimpleGraph V} {a b c d : V} (h₁ : G.Adj a b) (h₂ : G.Adj c d)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) : eIdx G h₁ ≠ eIdx G h₂ :=
  fun h => hne (Sym2.eq_iff.1 (congrArg Subtype.val h))

theorem tri_edge_cases {G : SimpleGraph V} {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) {i j : V} (h : G.Adj i j) (hi : i ∈ ({a, b, c} : Finset V))
    (hj : j ∈ ({a, b, c} : Finset V)) :
    eIdx G h = eIdx G hab ∨ eIdx G h = eIdx G hac ∨ eIdx G h = eIdx G hbc := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  all_goals first
    | exact absurd h G.irrefl
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact Or.inl (Subtype.ext Sym2.eq_swap)
    | exact Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))
    | exact Or.inr (Or.inr (Subtype.ext Sym2.eq_swap))

/-- The incidence vector of one edge. -/
def edgeInd (G : SimpleGraph V) {a b : V} (h : G.Adj a b) : G.edgeSet → ℝ :=
  fun e => if e = eIdx G h then 1 else 0

theorem sum_ind (S : Finset V) : ∑ v, ind S v = S.card := by
  simp [ind]

/-- The state "edge `ab` selected". -/
theorem edge_state {G : SimpleGraph V} {a b : V} (h : G.Adj a b) {B : Finset V} (ha : a ∈ B)
    (hb : b ∈ B) : ((edgeInd G h, ind {a, b}) : StateSpace G) ∈ states G B := by
  have hab := G.ne_of_adj h
  let A : Matrix V V ℝ := fun i j => if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0
  have hsym : ∀ i j, A i j = A j i := by
    intro i j
    simp only [A]
    by_cases h1 : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rw [if_pos h1, if_pos (by tauto)]
    · rw [if_neg h1, if_neg (by tauto)]
  have hsupp : ∀ i j, A i j ≠ 0 → i ∈ ({a, b} : Finset V) ∧ j ∈ ({a, b} : Finset V) := by
    intro i j hne
    simp only [A] at hne
    split_ifs at hne with hc
    · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · exact absurd rfl hne
  have hherm : A.IsHermitian := Matrix.IsHermitian.ext fun i j => by simp [hsym j i]
  refine ⟨{a, b}, ?_, ⟨A, ⟨hherm, ?_, ?_⟩, hsupp, ?_⟩, rfl⟩
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  · rw [posSemidef_iff_quad]
    refine ⟨isHermitian_one.add hherm, fun y => ?_⟩
    rw [quad_one_add_support A {a, b} hsupp y, Finset.sum_pair hab, Finset.sum_pair hab,
      Finset.sum_pair hab]
    have hAaa : A a a = 0 := by simp [A, hab]
    have hAbb : A b b = 0 := by simp [A, hab.symm]
    have hAab : A a b = 1 := by simp [A]
    have hAba : A b a = 1 := by simp [A]
    rw [hAaa, hAbb, hAab, hAba]
    have h2 := Finset.sum_le_univ_sum_of_nonneg (s := ({a, b} : Finset V))
      (f := fun i => y i ^ 2) (fun i => sq_nonneg _)
    rw [Finset.sum_pair hab] at h2
    nlinarith [sq_nonneg (y a + y b)]
  · intro i j hij
    simp only [A]
    rw [if_neg]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hij h
    · exact hij h.symm
  · intro i j hij
    show edgeInd G h (eIdx G hij) = |A i j| ^ (2 : ℝ)
    simp only [edgeInd, A]
    by_cases hc : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rw [if_pos hc, if_pos (Subtype.ext (Sym2.eq_iff.2 hc))]; simp
    · rw [if_neg hc, if_neg (fun h' => hc (Sym2.eq_iff.1 (congrArg Subtype.val h')))]
      simp [Real.zero_rpow (show (2 : ℝ) ≠ 0 by norm_num)]

/-- The empty state. -/
theorem zero_state (G : SimpleGraph V) (B : Finset V) : (0 : StateSpace G) ∈ states G B := by
  refine ⟨∅, Finset.empty_subset _, ⟨0, feasible_zero G, fun i j h => absurd rfl h,
    fun i j h => ?_⟩, ?_⟩
  · simp [Real.zero_rpow (show (2 : ℝ) ≠ 0 by norm_num)]
  · funext v; simp [ind]

theorem quad_tri (W : Matrix V V ℝ) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {lam : ℝ} (hd : ∀ i ∈ ({a, b, c} : Finset V), W i i = lam)
    (hs : ∀ i ∈ ({a, b, c} : Finset V), ∀ j ∈ ({a, b, c} : Finset V), W i j = W j i)
    (y : V → ℝ) :
    ∑ i ∈ ({a, b, c} : Finset V), ∑ j ∈ ({a, b, c} : Finset V), y i * W i j * y j =
      lam * (y a ^ 2 + y b ^ 2 + y c ^ 2) +
        2 * (W a b * y a * y b + W a c * y a * y c + W b c * y b * y c) := by
  have haa := hd a (by simp)
  have hbb := hd b (by simp)
  have hcc := hd c (by simp)
  have hba := hs b (by simp) a (by simp)
  have hca := hs c (by simp) a (by simp)
  have hcb := hs c (by simp) b (by simp)
  simp only [Finset.sum_insert (show a ∉ ({b, c} : Finset V) by simp [hab, hac]),
    Finset.sum_insert (show b ∉ ({c} : Finset V) by simp [hbc]), Finset.sum_singleton]
  rw [haa, hbb, hcc, hba, hca, hcb]
  ring

/-- A positive semidefinite `W` on a triangle with zero diagonal vanishes on the triangle. -/
theorem tri_off_zero (W : Matrix V V ℝ) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hd : ∀ i ∈ ({a, b, c} : Finset V), W i i = 0)
    (hs : ∀ i ∈ ({a, b, c} : Finset V), ∀ j ∈ ({a, b, c} : Finset V), W i j = W j i)
    (hpsd : ∀ y : V → ℝ, 0 ≤ ∑ i ∈ ({a, b, c} : Finset V), ∑ j ∈ ({a, b, c} : Finset V),
      y i * W i j * y j) :
    W a b = 0 ∧ W a c = 0 ∧ W b c = 0 := by
  have hq := fun y => (quad_tri W hab hac hbc hd hs y) ▸ hpsd y
  have h1 := hq (fun v => if v = a then 1 else if v = b then -W a b else 0)
  have h2 := hq (fun v => if v = a then 1 else if v = c then -W a c else 0)
  have h3 := hq (fun v => if v = b then 1 else if v = c then -W b c else 0)
  simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (W a b), sq_nonneg (W a c), sq_nonneg (W b c)]

/-- The full triangle state (Proposition 2.2, homogeneous form, scaled by `1/λ`). -/
theorem full_state {G : SimpleGraph V} {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) {lam : ℝ} (hl : 0 < lam) {W : Matrix V V ℝ}
    (hd : ∀ i ∈ ({a, b, c} : Finset V), W i i = lam)
    (hs : ∀ i ∈ ({a, b, c} : Finset V), ∀ j ∈ ({a, b, c} : Finset V), W i j = W j i)
    (hpsd : ∀ y : V → ℝ, 0 ≤ ∑ i ∈ ({a, b, c} : Finset V), ∑ j ∈ ({a, b, c} : Finset V),
      y i * W i j * y j)
    {t : G.edgeSet → ℝ}
    (hout : ∀ i j (h : G.Adj i j), ¬ (i ∈ ({a, b, c} : Finset V) ∧ j ∈ ({a, b, c} : Finset V)) →
      t (eIdx G h) = 0)
    (h1 : t (eIdx G hab) = (lam + W a b) / (2 * lam))
    (h2 : t (eIdx G hac) = (lam + W a c) / (2 * lam))
    (h3 : t (eIdx G hbc) = (lam + W b c) / (2 * lam)) :
    ((t, ind {a, b, c}) : StateSpace G) ∈ states G {a, b, c} := by
  have hab' := G.ne_of_adj hab
  have hac' := G.ne_of_adj hac
  have hbc' := G.ne_of_adj hbc
  refine ⟨{a, b, c}, subset_rfl, (mem_localImage_triangle_iff hab hac hbc t).2 ⟨hout, ?_⟩, rfl⟩
  rw [mem_sqTri_iff_lift]
  refine ⟨1, zero_le_one, le_rfl, fun y₁ y₂ y₃ => ?_⟩
  have hq := (quad_tri W hab' hac' hbc' hd hs _) ▸
    hpsd (fun v => if v = a then y₁ else if v = b then y₂ else if v = c then y₃ else 0)
  simp only [if_pos rfl, if_neg hab'.symm, if_neg hac'.symm, if_neg hbc'.symm] at hq
  show 0 ≤ liftQ 1 (t (eIdx G hab)) (t (eIdx G hac)) (t (eIdx G hbc)) y₁ y₂ y₃
  rw [h1, h2, h3]
  have key : liftQ 1 ((lam + W a b) / (2 * lam)) ((lam + W a c) / (2 * lam))
      ((lam + W b c) / (2 * lam)) y₁ y₂ y₃ =
      lam⁻¹ * (lam * (y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2) +
        2 * (W a b * y₁ * y₂ + W a c * y₁ * y₃ + W b c * y₂ * y₃)) := by
    unfold liftQ
    field_simp
    ring
  rw [key]
  exact mul_nonneg (inv_nonneg.2 hl.le) hq

theorem degIn_tri {G : SimpleGraph V} [DecidableRel G.Adj] {a b c : V} (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : G.Adj b c) (p : G.edgeSet → ℝ) (v : V) :
    degIn G {a, b, c} p v = ind {a, b} v * p (eIdx G hab) + ind {a, c} v * p (eIdx G hac) +
      ind {b, c} v * p (eIdx G hbc) := by
  have hab' := G.ne_of_adj hab
  have hac' := G.ne_of_adj hac
  have hbc' := G.ne_of_adj hbc
  have e1 : eIdx G hab.symm = eIdx G hab := eIdx_symm G hab
  have e2 : eIdx G hac.symm = eIdx G hac := eIdx_symm G hac
  have e3 : eIdx G hbc.symm = eIdx G hbc := eIdx_symm G hbc
  unfold degIn
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c} : Finset V))]
  · simp only [Finset.sum_insert (show a ∉ ({b, c} : Finset V) by simp [hab', hac']),
      Finset.sum_insert (show b ∉ ({c} : Finset V) by simp [hbc']), Finset.sum_singleton]
    by_cases hva : v = a
    · subst hva
      simp [ind, hab, hac, hab', hac', G.irrefl]
    by_cases hvb : v = b
    · subst hvb
      simp [ind, hab.symm, hbc, hab', hbc', hva, G.irrefl, e1]
    by_cases hvc : v = c
    · subst hvc
      simp [ind, hac.symm, hbc.symm, hac', hbc', hva, hvb, G.irrefl, e2, e3]
    · simp [ind, hva, hvb, hvc]
  · intro w _ hw
    split_ifs with h1 h2
    · exact absurd h2.2 hw
    · rfl
    · rfl

theorem edgeMass_tri {G : SimpleGraph V} [DecidableRel G.Adj] {a b c : V} (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : G.Adj b c) (p : G.edgeSet → ℝ) :
    edgeMass G {a, b, c} p = p (eIdx G hab) + p (eIdx G hac) + p (eIdx G hbc) := by
  have hab' := G.ne_of_adj hab
  have hac' := G.ne_of_adj hac
  have hbc' := G.ne_of_adj hbc
  unfold edgeMass
  simp only [degIn_tri hab hac hbc, Finset.sum_add_distrib, ← Finset.sum_mul, sum_ind,
    Finset.card_pair hab', Finset.card_pair hac', Finset.card_pair hbc']
  push_cast
  ring

theorem restrict_tri {G : SimpleGraph V} {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) (p : G.edgeSet → ℝ) :
    restrictVec G {a, b, c} p = p (eIdx G hab) • edgeInd G hab + p (eIdx G hac) • edgeInd G hac +
      p (eIdx G hbc) • edgeInd G hbc := by
  have hab' := G.ne_of_adj hab
  have hac' := G.ne_of_adj hac
  have hbc' := G.ne_of_adj hbc
  have n1 : eIdx G hab ≠ eIdx G hac := eIdx_ne hab hac (by tauto)
  have n2 : eIdx G hab ≠ eIdx G hbc := eIdx_ne hab hbc (by tauto)
  have n3 : eIdx G hac ≠ eIdx G hbc := eIdx_ne hac hbc (by tauto)
  refine edge_funext fun i j h => ?_
  rw [restrictVec_apply G _ _ i j h]
  show _ = (p (eIdx G hab) • edgeInd G hab + p (eIdx G hac) • edgeInd G hac +
      p (eIdx G hbc) • edgeInd G hbc) (eIdx G h)
  split_ifs with hin
  · show p (eIdx G h) = _
    rcases tri_edge_cases hab hac hbc h hin.1 hin.2 with he | he | he <;> rw [he] <;>
      simp [edgeInd, n1, n2, n3, n1.symm, n2.symm, n3.symm]
  · have hne : ∀ {u w : V} (huw : G.Adj u w), u ∈ ({a, b, c} : Finset V) →
        w ∈ ({a, b, c} : Finset V) → eIdx G h ≠ eIdx G huw := by
      intro u w huw hu hw he
      apply hin
      rcases Sym2.eq_iff.1 (congrArg Subtype.val he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hu, hw⟩
      · exact ⟨hw, hu⟩
    simp [edgeInd, hne hab (by simp) (by simp), hne hac (by simp) (by simp),
      hne hbc (by simp) (by simp)]

end PSDPowered
