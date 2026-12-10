/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.Theorem61
public import PSDPowered.Cactus

/-!
# Corollary 6.2 (Paper III): cactus graphs

If every member of a tree-like cover of the edges has at most two vertices or is the vertex set
of an induced cycle (the blocks of a cactus), the matching polytope of a triangle-free member in
the system (6.1) can be replaced by its degree inequalities and, for an odd cycle, the single
inequality `∑_{e ∈ E(B)} p_e ≤ (|B| - 1)/2` (`PSDPowered.System62`). Cycles of length three are
triangle members and keep their `3 × 3` PSD block.

* `PSDPowered.toBlock_mem_matching_iff`: the matching polytope of `G[B]` for `|B| ≤ 2` or `B` an
  induced cycle, through Edmonds' theorem (imported from the Paper II / Edmonds package): proper
  vertex subsets of a cycle induce paths, covered by the smaller class of a 2-coloring.
* `PSDPowered.corollary_6_2`, `PSDPowered.corollary_6_2_cactus`, `PSDPowered.corollary_6_2_blocks`:
  `H₂(G) = {x | System62 G l x}`.

The size count `O(|V| + |E|)` of the paper is a reading of the system: `|E|` edge variables, one
scalar and one `3 × 3` matrix per triangle, and linearly many scalar inequalities; it is not
stated as a separate theorem.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Edge sums of a graph -/

section EdgeSums

variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The weighted degree as a sum over the edges containing the vertex. -/
theorem nbr_sum_eq (q : H.edgeSet → ℝ) (v : V) :
    (∑ w, if h : H.Adj v w then q (eIdx H h) else 0) =
      ∑ e : H.edgeSet, if v ∈ (e : Sym2 V) then q e else 0 := by
  have h1 : ∀ e : H.edgeSet, (if v ∈ (e : Sym2 V) then q e else 0) =
      ∑ w, if (e : Sym2 V) = s(v, w) then q e else 0 := by
    intro e
    by_cases hv : v ∈ (e : Sym2 V)
    · rw [if_pos hv]
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hv
      rw [Finset.sum_eq_single w]
      · rw [if_pos hw]
      · intro w' _ hw'
        rw [if_neg]
        intro h
        rw [hw] at h
        exact hw' (Sym2.congr_right.1 h).symm
      · simp
    · rw [if_neg hv]
      symm
      refine Finset.sum_eq_zero fun w _ => if_neg ?_
      intro h
      apply hv
      rw [h]
      exact Sym2.mem_mk_left v w
  have h2 : ∀ w, (if h : H.Adj v w then q (eIdx H h) else 0) =
      ∑ e : H.edgeSet, if (e : Sym2 V) = s(v, w) then q e else 0 := by
    intro w
    by_cases hvw : H.Adj v w
    · rw [dif_pos hvw, Finset.sum_eq_single (eIdx H hvw)]
      · exact (if_pos rfl).symm
      · intro e _ he
        rw [if_neg]
        intro h
        exact he (Subtype.ext h)
      · simp
    · rw [dif_neg hvw]
      symm
      refine Finset.sum_eq_zero fun e _ => if_neg ?_
      intro h
      apply hvw
      have := e.2
      rw [h] at this
      exact H.mem_edgeSet.1 this
  simp only [h1, h2]
  exact Finset.sum_comm

/-- The cut of a vertex is the set of edges containing it. -/
theorem cut_sum_eq (q : H.edgeSet → ℝ) (v : V) :
    ∑ e ∈ MatchingPolytope.cutEdges H {v}, q e =
      ∑ e : H.edgeSet, if v ∈ (e : Sym2 V) then q e else 0 := by
  rw [MatchingPolytope.cutEdges, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => if_congr ?_ rfl rfl
  constructor
  · rintro ⟨⟨u, hu, huv⟩, -⟩
    rw [Finset.mem_singleton] at huv
    exact huv ▸ hu
  · intro hv
    refine ⟨⟨v, hv, Finset.mem_singleton_self v⟩, ?_⟩
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hv
    have hadj : H.Adj v w := by
      have := e.2
      rw [hw] at this
      exact H.mem_edgeSet.1 this
    refine ⟨w, hw ▸ Sym2.mem_mk_right v w, ?_⟩
    rw [Finset.mem_singleton]
    exact (H.ne_of_adj hadj).symm

/-- Handshake: every edge has two endpoints. -/
theorem sum_nbr_sum (q : H.edgeSet → ℝ) :
    ∑ v, ∑ e : H.edgeSet, (if v ∈ (e : Sym2 V) then q e else 0) = 2 * ∑ e : H.edgeSet, q e := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun v => v ∈ (e : Sym2 V)).card = 2 := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := H.ne_of_adj (H.mem_edgeSet.1 he)
      rw [show (Finset.univ.filter fun v => v ∈ s(a, b)) = {a, b} by
        ext v; simp [Sym2.mem_iff]]
      exact Finset.card_pair hab
  rw [hc]
  push_cast
  ring

/-- **Vertex cover bound.** If every edge inside `S` meets `X` and every weighted degree is at
most one, the edge mass inside `S` is at most `|X|`. -/
theorem inner_le_card {q : H.edgeSet → ℝ} (hq : ∀ e, 0 ≤ q e)
    (hdeg : ∀ v, ∑ e : H.edgeSet, (if v ∈ (e : Sym2 V) then q e else 0) ≤ 1)
    {S X : Finset V}
    (hX : ∀ e : H.edgeSet, (∀ u ∈ (e : Sym2 V), u ∈ S) → ∃ v ∈ X, v ∈ (e : Sym2 V)) :
    ∑ e ∈ MatchingPolytope.innerEdges H S, q e ≤ X.card := by
  have hnn : ∀ (e : H.edgeSet) (v : V), 0 ≤ if v ∈ (e : Sym2 V) then q e else 0 := by
    intro e v; split_ifs
    · exact hq e
    · exact le_rfl
  calc ∑ e ∈ MatchingPolytope.innerEdges H S, q e
      ≤ ∑ e ∈ MatchingPolytope.innerEdges H S, ∑ v ∈ X,
          (if v ∈ (e : Sym2 V) then q e else 0) := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨v, hv, hve⟩ := hX e (Finset.mem_filter.1 he).2
        have := Finset.single_le_sum (f := fun v => if v ∈ (e : Sym2 V) then q e else 0)
          (fun v _ => hnn e v) hv
        simpa [if_pos hve] using this
    _ ≤ ∑ e : H.edgeSet, ∑ v ∈ X, (if v ∈ (e : Sym2 V) then q e else 0) :=
        Finset.sum_le_univ_sum_of_nonneg fun e => Finset.sum_nonneg fun v _ => hnn e v
    _ = ∑ v ∈ X, ∑ e : H.edgeSet, (if v ∈ (e : Sym2 V) then q e else 0) := Finset.sum_comm
    _ ≤ ∑ _v ∈ X, (1 : ℝ) := Finset.sum_le_sum fun v _ => hdeg v
    _ = X.card := by simp

end EdgeSums

/-! ## Odd sets of a cycle and of a small block -/

theorem card_le_of_double {X S : Finset V} (hS : Odd S.card) (h : 2 * X.card ≤ S.card) :
    (X.card : ℝ) ≤ ((S.card : ℝ) - 1) / 2 := by
  obtain ⟨k, hk⟩ := hS
  have : 2 * X.card ≤ 2 * k := by omega
  have h' : (X.card : ℝ) ≤ k := by exact_mod_cast (by omega : X.card ≤ k)
  rw [hk]; push_cast; linarith

theorem pos_parity {m t i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hit : i ≠ t) (hjt : j ≠ t)
    (ht : t ≤ m) (hc : Consec m i j) :
    (if t < i then i - t - 1 else i + m - t) % 2 ≠ (if t < j then j - t - 1 else j + m - t) % 2 := by
  unfold Consec at hc
  split_ifs <;> omega

/-- The edges of `G[B]` for an induced cycle `B`. -/
theorem cyc_adj {G : SimpleGraph V} {B : Finset V} {v : ℕ → V} {m : ℕ}
    (hC : IsCycleSet G B v m) {a b : V} (h : (blockGraph G B).Adj a b) :
    ∃ i j, i ≤ m ∧ j ≤ m ∧ v i = a ∧ v j = b ∧ Consec m i j := by
  obtain ⟨hab, ha, hb⟩ := blockGraph_adj.1 h
  obtain ⟨i, hi, rfl⟩ := (hC.2.2.1 a).1 ha
  obtain ⟨j, hj, rfl⟩ := (hC.2.2.1 _).1 hb
  exact ⟨i, j, hi, hj, rfl, rfl, (hC.2.2.2 i j hi hj).1 hab⟩

theorem card_cycleSet {G : SimpleGraph V} {B : Finset V} {v : ℕ → V} {m : ℕ}
    (hC : IsCycleSet G B v m) : B.card = m + 1 := by
  have hB : B = (Finset.range (m + 1)).image v := by
    ext p
    rw [hC.2.2.1 p, Finset.mem_image]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  rw [hB, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact hC.2.1 i j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hij

/-- Destructuring an edge of `G[B]`. -/
theorem edge_cases {H : SimpleGraph V} (e : H.edgeSet) :
    ∃ a b, H.Adj a b ∧ (e : Sym2 V) = s(a, b) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ a b => exact ⟨a, b, H.mem_edgeSet.1 he, rfl⟩

/-- **Odd sets of an induced cycle.** -/
theorem cycle_odd_bound {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V} {v : ℕ → V}
    {m : ℕ} (hC : IsCycleSet G B v m) {q : (blockGraph G B).edgeSet → ℝ} (hq : ∀ e, 0 ≤ q e)
    (hdeg : ∀ w, ∑ e : (blockGraph G B).edgeSet, (if w ∈ (e : Sym2 V) then q e else 0) ≤ 1)
    (hodd : Odd B.card → ∑ e : (blockGraph G B).edgeSet, q e ≤ ((B.card : ℝ) - 1) / 2)
    {S : Finset V} (hS : Odd S.card) :
    ∑ e ∈ MatchingPolytope.innerEdges (blockGraph G B) S, q e ≤ ((S.card : ℝ) - 1) / 2 := by
  have hcard := card_cycleSet hC
  by_cases hBS : B ⊆ S
  · by_cases hSB : S ⊆ B
    · have hEq : S = B := Finset.Subset.antisymm hSB hBS
      subst hEq
      calc _ ≤ ∑ e : (blockGraph G S).edgeSet, q e :=
            Finset.sum_le_univ_sum_of_nonneg hq
        _ ≤ _ := hodd hS
    · -- the even-indexed vertices cover every edge of the cycle
      set X : Finset V := ((Finset.range (m + 1)).filter fun i => i % 2 = 0).image v with hX
      have hXc : X.card ≤ m / 2 + 1 := by
        refine (Finset.card_image_le).trans ?_
        have hsub : ((Finset.range (m + 1)).filter fun i => i % 2 = 0) ⊆
            (Finset.range (m / 2 + 1)).image (fun k => 2 * k) := by
          intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          rw [Finset.mem_image]
          exact ⟨i / 2, Finset.mem_range.2 (by omega), by omega⟩
        refine (Finset.card_le_card hsub).trans ?_
        exact (Finset.card_image_le).trans (by simp)
      have hlt : B.card < S.card := by
        refine Finset.card_lt_card ⟨hBS, hSB⟩
      refine (inner_le_card _ hq hdeg (X := X) ?_).trans
        (card_le_of_double hS (by obtain ⟨k, hk⟩ := hS; omega))
      intro e _
      obtain ⟨a, b, hab, he⟩ := edge_cases e
      obtain ⟨i, j, hi, hj, rfl, rfl, hc⟩ := cyc_adj hC hab
      rw [he]
      have : i % 2 = 0 ∨ j % 2 = 0 := by unfold Consec at hc; omega
      rcases this with h | h
      · exact ⟨v i, Finset.mem_image.2 ⟨i, Finset.mem_filter.2
          ⟨Finset.mem_range.2 (by omega), h⟩, rfl⟩, Sym2.mem_mk_left _ _⟩
      · exact ⟨v j, Finset.mem_image.2 ⟨j, Finset.mem_filter.2
          ⟨Finset.mem_range.2 (by omega), h⟩, rfl⟩, Sym2.mem_mk_right _ _⟩
  · -- a vertex `v t` of the cycle is missing: 2-color the remaining paths
    obtain ⟨p, hpB, hpS⟩ := Finset.not_subset.1 hBS
    obtain ⟨t, ht, rfl⟩ := (hC.2.2.1 p).1 hpB
    let pos : ℕ → ℕ := fun i => if t < i then i - t - 1 else i + m - t
    let X : ℕ → Finset V := fun c =>
      S.filter fun p => ∃ i, i ≤ m ∧ v i = p ∧ pos i % 2 = c
    have hcov : ∀ c, c < 2 → ∀ e : (blockGraph G B).edgeSet,
        (∀ u ∈ (e : Sym2 V), u ∈ S) → ∃ w ∈ X c, w ∈ (e : Sym2 V) := by
      intro c hc2 e he
      obtain ⟨a, b, hab, hee⟩ := edge_cases e
      rw [hee] at he ⊢
      have haS := he a (Sym2.mem_mk_left a b)
      have hbS := he b (Sym2.mem_mk_right a b)
      obtain ⟨i, j, hi, hj, rfl, rfl, hcons⟩ := cyc_adj hC hab
      have hit : i ≠ t := by rintro rfl; exact hpS haS
      have hjt : j ≠ t := by rintro rfl; exact hpS hbS
      have hpar := pos_parity hi hj hit hjt ht hcons
      have : pos i % 2 = c ∨ pos j % 2 = c := by
        simp only [pos] at hpar ⊢; omega
      rcases this with h | h
      · exact ⟨v i, Finset.mem_filter.2 ⟨haS, i, hi, rfl, h⟩, Sym2.mem_mk_left _ _⟩
      · exact ⟨v j, Finset.mem_filter.2 ⟨hbS, j, hj, rfl, h⟩, Sym2.mem_mk_right _ _⟩
    have hdisj : Disjoint (X 0) (X 1) := by
      refine Finset.disjoint_left.2 fun p hp0 hp1 => ?_
      obtain ⟨-, i, hi, hvi, h0⟩ := Finset.mem_filter.1 hp0
      obtain ⟨-, i', hi', hvi', h1⟩ := Finset.mem_filter.1 hp1
      have := hC.2.1 i i' hi hi' (hvi.trans hvi'.symm)
      subst this
      omega
    have hsum : (X 0).card + (X 1).card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    rcases le_total (X 0).card (X 1).card with h | h
    · exact (inner_le_card _ hq hdeg (hcov 0 (by norm_num))).trans
        (card_le_of_double hS (by omega))
    · exact (inner_le_card _ hq hdeg (hcov 1 (by norm_num))).trans
        (card_le_of_double hS (by omega))

/-- **Odd sets of a block with at most two vertices.** -/
theorem small_odd_bound {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V}
    (hB : B.card ≤ 2) {q : (blockGraph G B).edgeSet → ℝ} (hq : ∀ e, 0 ≤ q e)
    (hdeg : ∀ w, ∑ e : (blockGraph G B).edgeSet, (if w ∈ (e : Sym2 V) then q e else 0) ≤ 1)
    {S : Finset V} (hS : Odd S.card) :
    ∑ e ∈ MatchingPolytope.innerEdges (blockGraph G B) S, q e ≤ ((S.card : ℝ) - 1) / 2 := by
  by_cases hex : ∃ a b, (blockGraph G B).Adj a b ∧ a ∈ S ∧ b ∈ S
  · obtain ⟨a, b, hab, haS, hbS⟩ := hex
    have hne : a ≠ b := (blockGraph G B).ne_of_adj hab
    obtain ⟨-, haB, hbB⟩ := blockGraph_adj.1 hab
    have hBeq : B = {a, b} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hne]; exact hB
    refine (inner_le_card _ hq hdeg (X := {a}) ?_).trans
      (card_le_of_double hS ?_)
    · intro e _
      obtain ⟨c, d, hcd, hee⟩ := edge_cases e
      obtain ⟨-, hcB, hdB⟩ := blockGraph_adj.1 hcd
      have hcd' : c ≠ d := (blockGraph G B).ne_of_adj hcd
      rw [hBeq] at hcB hdB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcB hdB
      refine ⟨a, Finset.mem_singleton_self a, ?_⟩
      rw [hee, Sym2.mem_iff]
      rcases hcB with rfl | rfl <;> rcases hdB with rfl | rfl
      · exact absurd rfl hcd'
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hcd'
    · have h2 : ({a, b} : Finset V) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card h2
      rw [Finset.card_pair hne] at this
      obtain ⟨k, hk⟩ := hS
      simp only [Finset.card_singleton]
      omega
  · refine (inner_le_card _ hq hdeg (X := ∅) ?_).trans
      (card_le_of_double hS (by simp))
    intro e he
    obtain ⟨c, d, hcd, hee⟩ := edge_cases e
    rw [hee] at he
    exact absurd ⟨c, d, hcd, he c (Sym2.mem_mk_left c d), he d (Sym2.mem_mk_right c d)⟩ hex

/-! ## The matching polytope of a cactus block -/

theorem degIn_eq_edgeSum (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (p : G.edgeSet → ℝ) (v : V) :
    degIn G B p v = ∑ e : (blockGraph G B).edgeSet,
      if v ∈ (e : Sym2 V) then toBlock G B p e else 0 := by
  rw [degIn_eq_occB]
  exact nbr_sum_eq (blockGraph G B) (toBlock G B p) v

theorem edgeMass_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (p : G.edgeSet → ℝ) :
    edgeMass G B p = ∑ e : (blockGraph G B).edgeSet, toBlock G B p e := by
  rw [edgeMass]
  simp only [degIn_eq_edgeSum]
  rw [sum_nbr_sum]
  ring

theorem degIn_zero_of_not_mem (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V} (p : G.edgeSet → ℝ)
    {v : V} (hv : v ∉ B) : degIn G B p v = 0 := by
  unfold degIn
  refine Finset.sum_eq_zero fun w _ => ?_
  split_ifs with h1 h2
  · exact absurd h2.1 hv
  · rfl
  · rfl

/-- **The matching polytope of a cactus block** (`|B| ≤ 2` or an induced cycle): degree
inequalities and, for odd `|B|`, the single inequality `∑_{e ∈ E(B)} p_e ≤ (|B| - 1)/2`. -/
theorem toBlock_mem_matching_iff {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V}
    (hB : B.card ≤ 2 ∨ ∃ (v : ℕ → V) (m : ℕ), IsCycleSet G B v m)
    {p : G.edgeSet → ℝ} (hp : ∀ e, 0 ≤ p e) :
    toBlock G B p ∈ convexHull ℝ (MatchingPolytope.matchingVectors (blockGraph G B)) ↔
      (∀ v ∈ B, degIn G B p v ≤ 1) ∧
      (Odd B.card → edgeMass G B p ≤ ((B.card : ℝ) - 1) / 2) := by
  rw [MatchingPolytope.edmonds_matching_polytope]
  constructor
  · rintro ⟨-, hdeg, hodd⟩
    refine ⟨fun v _ => ?_, fun hB' => ?_⟩
    · rw [degIn_eq_edgeSum, ← cut_sum_eq]
      exact hdeg v
    · rw [edgeMass_eq_sum]
      refine le_of_eq_of_le ?_ (hodd B hB')
      refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
      exfalso
      apply he
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u hu => ?_⟩
      obtain ⟨a, b, hab, hee⟩ := edge_cases e
      rw [hee, Sym2.mem_iff] at hu
      obtain ⟨-, ha, hb⟩ := blockGraph_adj.1 hab
      rcases hu with rfl | rfl <;> assumption
  · rintro ⟨hdeg, hodd⟩
    have hq : ∀ e, 0 ≤ toBlock G B p e := fun e => hp _
    have hdeg' : ∀ w, ∑ e : (blockGraph G B).edgeSet,
        (if w ∈ (e : Sym2 V) then toBlock G B p e else 0) ≤ 1 := by
      intro w
      rw [← degIn_eq_edgeSum]
      by_cases hw : w ∈ B
      · exact hdeg w hw
      · rw [degIn_zero_of_not_mem G p hw]; norm_num
    refine ⟨hq, fun v => ?_, fun S hS => ?_⟩
    · rw [cut_sum_eq]; exact hdeg' v
    · rcases hB with hB | ⟨v, m, hC⟩
      · exact small_odd_bound hB hq hdeg' hS
      · exact cycle_odd_bound hC hq hdeg'
          (fun h => by rw [← edgeMass_eq_sum]; exact hodd h) hS

/-! ## Corollary 6.2 -/

/-- **The system of Corollary 6.2**: the system (6.1) in which the matching polytope of every
triangle-free member is replaced by the degree inequalities and, for odd `|B|`, the inequality
`∑_{e ∈ E(B)} p_e ≤ (|B| - 1)/2`. -/
def System62 (G : SimpleGraph V) [DecidableRel G.Adj] (l : List (Finset V))
    (x : G.edgeSet → ℝ) : Prop :=
  ∃ (p : G.edgeSet → ℝ) (lam : Fin l.length → ℝ) (W : Fin l.length → Matrix V V ℝ),
    (∀ e, 0 ≤ p e) ∧
    (∀ k : Fin l.length, TriFree G (blk l k) →
      (∀ v ∈ blk l k, degIn G (blk l k) p v ≤ 1) ∧
      (Odd (blk l k).card → edgeMass G (blk l k) p ≤ (((blk l k).card : ℝ) - 1) / 2)) ∧
    (∀ k : Fin l.length, IsTriSet G (blk l k) →
      0 ≤ lam k ∧ (∀ i ∈ blk l k, W k i i = lam k) ∧
      (∀ i ∈ blk l k, ∀ j ∈ blk l k, W k i j = W k j i) ∧
      (∀ y : V → ℝ, 0 ≤ ∑ i ∈ blk l k, ∑ j ∈ blk l k, y i * W k i j * y j) ∧
      lam k + edgeMass G (blk l k) p ≤ 1) ∧
    (∀ v, deg G p v + ∑ k, triLam G l lam v k ≤ 1) ∧
    ∀ i j (h : G.Adj i j), x (eIdx G h) = p (eIdx G h) + ∑ k, triW G l lam W i j k

theorem system62_iff {G : SimpleGraph V} [DecidableRel G.Adj] {l : List (Finset V)}
    (hcls : ∀ B ∈ l, B.card ≤ 2 ∨ ∃ (v : ℕ → V) (m : ℕ), IsCycleSet G B v m)
    (x : G.edgeSet → ℝ) : System62 G l x ↔ System61 G l x := by
  constructor
  · rintro ⟨p, lam, W, hp, hM, hT, hv, hx⟩
    exact ⟨p, lam, W, hp, fun k hk =>
      (toBlock_mem_matching_iff (hcls _ (blk_mem k.2)) hp).2 (hM k hk), hT, hv, hx⟩
  · rintro ⟨p, lam, W, hp, hM, hT, hv, hx⟩
    exact ⟨p, lam, W, hp, fun k hk =>
      (toBlock_mem_matching_iff (hcls _ (blk_mem k.2)) hp).1 (hM k hk), hT, hv, hx⟩

/-- An induced cycle is a triangle (length three) or triangle-free (length at least four). -/
theorem cycleSet_cls {G : SimpleGraph V} {B : Finset V} {v : ℕ → V} {m : ℕ}
    (hC : IsCycleSet G B v m) : IsTriSet G B ∨ TriFree G B := by
  obtain ⟨hm, hinj, hmem, hadj⟩ := hC
  by_cases h2 : m = 2
  · subst h2
    left
    refine ⟨v 0, v 1, v 2, (hadj 0 1 (by omega) (by omega)).2 (by unfold Consec; omega),
      (hadj 0 2 (by omega) (by omega)).2 (by unfold Consec; omega),
      (hadj 1 2 (by omega) (by omega)).2 (by unfold Consec; omega), ?_⟩
    ext p
    rw [hmem p]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      interval_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, le_rfl, rfl⟩
  · right
    intro a ha b hb c hc hab hbc hca
    obtain ⟨i, hi, rfl⟩ := (hmem a).1 ha
    obtain ⟨j, hj, rfl⟩ := (hmem b).1 hb
    obtain ⟨k, hk, rfl⟩ := (hmem c).1 hc
    have h1 := (hadj i j hi hj).1 hab
    have h2' := (hadj j k hj hk).1 hbc
    have h3 := (hadj k i hk hi).1 hca
    unfold Consec at h1 h2' h3
    omega

/-- **Corollary 6.2.** For a tree-like cover of the edges whose members have at most two
vertices or are induced cycles, `H₂(G)` is the projection of the system `System62`. -/
theorem corollary_6_2 (G : SimpleGraph V) [DecidableRel G.Adj] (l : List (Finset V))
    (hl : TreeLike l) (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B)
    (hcls : ∀ B ∈ l, B.card ≤ 2 ∨ ∃ (v : ℕ → V) (m : ℕ), IsCycleSet G B v m) :
    powerHull G 2 = {x | System62 G l x} := by
  rw [theorem_6_1 G l hl hcov fun B hB => ?_]
  · ext x
    exact (system62_iff hcls x).symm
  · rcases hcls B hB with h | ⟨v, m, hC⟩
    · exact Or.inr (triFree_of_card_le_two h)
    · exact cycleSet_cls hC

/-- **Corollary 6.2 for a cactus cover.** -/
theorem corollary_6_2_cactus (G : SimpleGraph V) [DecidableRel G.Adj] (C : CactusCover G) :
    powerHull G 2 = {x | System62 G C.l x} :=
  corollary_6_2 G C.l C.treeLike C.cover fun B hB =>
    (C.piece B hB).imp id fun h => ⟨_, _, h⟩

/-- **Corollary 6.2 for the blocks of `G`.** If every nonseparable vertex set has at most two
vertices or is an induced cycle, then on the block list of `PSDPowered.exists_blocks`,
`H₂(G)` is the projection of `System62`. -/
theorem corollary_6_2_blocks (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ B : Finset V, Nonsep G B →
      B.card ≤ 2 ∨ ∃ (v : ℕ → V) (m : ℕ), IsCycleSet G B v m) :
    ∃ l : List (Finset V), TreeLike l ∧ (∀ B ∈ l, Nonsep G B) ∧
      (∀ S : Finset V, Nonsep G S → 2 ≤ S.card → ∃ B ∈ l, S ⊆ B) ∧
      powerHull G 2 = {x | System62 G l x} := by
  obtain ⟨l, ht, hns, he, -, hmax⟩ := exists_blocks G
  exact ⟨l, ht, hns, hmax, corollary_6_2 G l ht he fun B hB => hG B (hns B hB)⟩

end PSDPowered
