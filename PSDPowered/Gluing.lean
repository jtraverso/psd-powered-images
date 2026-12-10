/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.GramTools
public import PSDPowered.BlockAssignment

/-!
# Gluing convexity over disjoint pieces; graphs without a three-edge path

* `PSDPowered.feasible_restrictTo`: a principal restriction of a feasible correction is
  feasible (Lemma 2.1 for induced subgraphs, extended by zero).
* `PSDPowered.convex_powerImage_of_pieces`: if pairwise disjoint vertex sets contain every edge
  and each local image `Q_r(G[B])` is convex, then `Q_r(G)` is convex ("Cartesian products over
  disjoint components", §4.1). The combination is assembled with `assignmentImage_subset`.
* `PSDPowered.P4Free`: no path `a – b – c – d` on four distinct vertices.
* `PSDPowered.P4Free.reachable_le_two`: in a `P4Free` graph, reachable vertices are at distance
  at most two.
* `PSDPowered.P4Free.piece`: every connected component of a `P4Free` graph is a triangle or a
  star (the combinatorial lemma of §4.1).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Restriction and gluing -/

/-- The principal restriction of a matrix to `S × S`, extended by zero. -/
def restrictTo (S : Finset V) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j => if i ∈ S ∧ j ∈ S then A i j else 0

theorem feasible_restrictTo {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : Feasible G A)
    (S : Finset V) : Feasible G (restrictTo S A) := by
  have hsym : ∀ i j, A i j = A j i := fun i j => by simpa using (hA.1.apply i j).symm
  refine ⟨IsHermitian.ext fun i j => ?_, ?_, fun i j h => ?_⟩
  · simp only [restrictTo, star_trivial, hsym j i]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  · rw [posSemidef_iff_quad]
    refine ⟨IsHermitian.ext fun i j => ?_, fun y => ?_⟩
    · simp only [Matrix.add_apply, one_apply, star_trivial, restrictTo, hsym j i]
      by_cases h : i = j
      · subst h; rfl
      · simp only [h, Ne.symm h, if_false]
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
    rw [quad_one_add]
    let yS : V → ℝ := fun i => if i ∈ S then y i else 0
    have hq := (posSemidef_iff_quad.1 hA.2.1).2 yS
    rw [quad_one_add] at hq
    have h1 : ∑ i, ∑ j, yS i * A i j * yS j = ∑ i, ∑ j, y i * restrictTo S A i j * y j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [yS, restrictTo]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
    have h2 : ∑ i, yS i ^ 2 ≤ ∑ i, y i ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [yS]
      split_ifs
      · exact le_rfl
      · simp; positivity
    linarith
  · simp [restrictTo, hA.2.2 i j h]

/-- The restriction of an edge vector to the edges inside `S`. -/
def restrictVec (G : SimpleGraph V) (S : Finset V) (x : G.edgeSet → ℝ) : G.edgeSet → ℝ :=
  fun e => if ∀ u ∈ (e : Sym2 V), u ∈ S then x e else 0

theorem restrictVec_apply (G : SimpleGraph V) (S : Finset V) (x : G.edgeSet → ℝ) (i j : V)
    (h : G.Adj i j) :
    restrictVec G S x ⟨s(i, j), G.mem_edgeSet.2 h⟩ =
      if i ∈ S ∧ j ∈ S then x ⟨s(i, j), G.mem_edgeSet.2 h⟩ else 0 := by
  simp [restrictVec]

theorem restrictVec_mem {G : SimpleGraph V} {r : ℝ} (hr : 0 < r) {x : G.edgeSet → ℝ}
    (hx : x ∈ powerImage G r) (S : Finset V) : restrictVec G S x ∈ localImage G r S := by
  obtain ⟨A, hA, hxA⟩ := hx
  refine ⟨restrictTo S A, feasible_restrictTo hA S, fun i j h => ?_, fun i j h => ?_⟩
  · simp only [restrictTo] at h
    split_ifs at h with hij
    · exact hij
    · exact absurd rfl h
  · rw [restrictVec_apply G S _ i j h, hxA i j h]
    simp only [restrictTo]
    split_ifs
    · rfl
    · simp [Real.zero_rpow hr.ne']

/-- **Gluing.** Convexity of `Q_r(G)` from convexity of the local images of pairwise disjoint
vertex sets containing every edge. -/
theorem convex_powerImage_of_pieces (G : SimpleGraph V) {r : ℝ} (hr : 0 < r)
    (l : List (Finset V))
    (hdisj : ∀ k k' : Fin l.length, k ≠ k' → Disjoint (blk l k) (blk l k'))
    (hcov : ∀ i j, G.Adj i j → ∃ k : Fin l.length, i ∈ blk l k ∧ j ∈ blk l k)
    (hconv : ∀ k : Fin l.length, Convex ℝ (localImage G r (blk l k))) :
    Convex ℝ (powerImage G r) := by
  intro x hx y hy a b ha hb hab
  refine assignmentImage_subset G hr l ⟨fun k => blk l k, fun k => subset_rfl, hdisj,
    fun k => a • restrictVec G (blk l k) x + b • restrictVec G (blk l k) y,
    fun k => hconv k (restrictVec_mem hr hx _) (restrictVec_mem hr hy _) ha hb hab, ?_⟩
  refine edge_funext fun i j h => ?_
  obtain ⟨k, hik, hjk⟩ := hcov i j h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · simp [restrictVec, hik, hjk]
  · intro k' _ hk'
    have hi' : i ∉ blk l k' := fun hi' => Finset.disjoint_left.1 (hdisj k' k hk') hi' hik
    simp [restrictVec, hi']
  · simp

/-! ## Graphs without a three-edge path -/

/-- `G` has no path `a – b – c – d` on four distinct vertices (not necessarily induced). -/
def P4Free (G : SimpleGraph V) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → a ≠ c → b ≠ d → a ≠ d → False

theorem P4Free.within_two {G : SimpleGraph V} (hG : P4Free G) {u p : V} (h : G.Reachable u p) :
    u = p ∨ G.Adj u p ∨ ∃ m, G.Adj u m ∧ G.Adj m p := by
  obtain ⟨q⟩ := h
  induction q with
  | nil => exact Or.inl rfl
  | @cons u m p hum q ih =>
    rcases ih with rfl | hmp | ⟨m', hmm', hm'p⟩
    · exact Or.inr (Or.inl hum)
    · exact Or.inr (Or.inr ⟨m, hum, hmp⟩)
    · by_cases h1 : u = p
      · exact Or.inl h1
      by_cases h2 : u = m'
      · subst h2; exact Or.inr (Or.inl hm'p)
      by_cases h3 : m = p
      · subst h3; exact Or.inr (Or.inl hum)
      exact (hG u m m' p hum hmm' hm'p h2 h3 h1).elim

/-- In a `P4Free` graph, a vertex of a triangle has no neighbour outside the triangle. -/
theorem P4Free.nbr_triangle {G : SimpleGraph V} (hG : P4Free G) {u w z p : V}
    (huw : G.Adj u w) (huz : G.Adj u z) (hwz : G.Adj w z) (hup : G.Adj u p) :
    p = w ∨ p = z := by
  by_contra hp
  push_neg at hp
  exact hG p u w z hup.symm huw hwz hp.1 (G.ne_of_adj huz) hp.2

/-- The vertex set of the connected component of `v`. -/
def compSet (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter fun u => G.Reachable v u

theorem mem_compSet {G : SimpleGraph V} [DecidableRel G.Adj] {v u : V} :
    u ∈ compSet G v ↔ G.Reachable v u := by
  simp [compSet]

/-- **Pieces of a `P4Free` graph.** The component of `v` is a triangle `{u, w, z}` or a star. -/
theorem P4Free.piece {G : SimpleGraph V} [DecidableRel G.Adj] (hG : P4Free G) (v : V) :
    (∃ u w z, G.Adj u w ∧ G.Adj u z ∧ G.Adj w z ∧ compSet G v = {u, w, z}) ∨
      ∃ c, c ∈ compSet G v ∧
        ∀ i j, i ∈ compSet G v → j ∈ compSet G v → G.Adj i j → i = c ∨ j = c := by
  by_cases hT : ∃ u w z, u ∈ compSet G v ∧ G.Adj u w ∧ G.Adj u z ∧ G.Adj w z
  · obtain ⟨u, w, z, hu, huw, huz, hwz⟩ := hT
    left
    refine ⟨u, w, z, huw, huz, hwz, ?_⟩
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      have hup : G.Reachable u p := (mem_compSet.1 hu).symm.trans (mem_compSet.1 hp)
      rcases hG.within_two hup with rfl | hadj | ⟨m, hum, hmp⟩
      · exact Or.inl rfl
      · exact Or.inr (hG.nbr_triangle huw huz hwz hadj)
      · rcases hG.nbr_triangle huw huz hwz hum with rfl | rfl
        · -- `m = w`
          rcases hG.nbr_triangle huw.symm hwz huz hmp with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
        · -- `m = z`
          rcases hG.nbr_triangle huz.symm hwz.symm huw hmp with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
    · have hvu := mem_compSet.1 hu
      rintro (rfl | rfl | rfl)
      · exact hu
      · exact mem_compSet.2 (hvu.trans huw.reachable)
      · exact mem_compSet.2 (hvu.trans huz.reachable)
  · right
    push_neg at hT
    have hv : v ∈ compSet G v := mem_compSet.2 (SimpleGraph.Reachable.refl v)
    by_cases hdeg : ∃ c ∈ compSet G v, ∃ a b, G.Adj c a ∧ G.Adj c b ∧ a ≠ b
    · obtain ⟨c, hc, a, b, hca, hcb, hab⟩ := hdeg
      refine ⟨c, hc, fun i j hi hj hij => ?_⟩
      by_contra hne
      push_neg at hne
      obtain ⟨hic, hjc⟩ := hne
      have hci : G.Reachable c i := (mem_compSet.1 hc).symm.trans (mem_compSet.1 hi)
      -- no triangle through vertices of the component
      have hnt : ∀ p q s, G.Reachable c p → G.Adj p q → G.Adj p s → ¬ G.Adj q s := by
        intro p q s hp hpq hps
        exact hT p q s (mem_compSet.2 ((mem_compSet.1 hc).trans hp)) hpq hps
      rcases hG.within_two hci with h | hcadj | ⟨m, hcm, hmi⟩
      · exact hic h.symm
      · -- `c – i – j`, with a second neighbour of `c` different from `i`
        obtain ⟨a', hca', ha'i⟩ : ∃ a', G.Adj c a' ∧ a' ≠ i := by
          by_cases h : a = i
          · exact ⟨b, hcb, fun h' => hab (h.trans h'.symm)⟩
          · exact ⟨a, hca, h⟩
        have hja' : j ≠ a' := by
          rintro rfl
          exact hnt c i j (SimpleGraph.Reachable.refl c) hcadj hca' hij
        exact hG a' c i j hca'.symm hcadj hij ha'i hjc.symm hja'.symm
      · by_cases hjm : j = m
        · subst hjm
          obtain ⟨a', hca', ha'm⟩ : ∃ a', G.Adj c a' ∧ a' ≠ j := by
            by_cases h : a = j
            · exact ⟨b, hcb, fun h' => hab (h.trans h'.symm)⟩
            · exact ⟨a, hca, h⟩
          have ha'i : a' ≠ i := by
            rintro rfl
            exact hnt c j a' (SimpleGraph.Reachable.refl c) hcm hca' hmi
          exact hG a' c j i hca'.symm hcm hmi ha'm (Ne.symm hic) ha'i
        · exact hG c m i j hcm hmi hij (Ne.symm hic) (Ne.symm hjm) (Ne.symm hjc)
    · push_neg at hdeg
      refine ⟨v, hv, fun i j hi hj hij => ?_⟩
      rcases hG.within_two (mem_compSet.1 hi) with h | hvi | ⟨m, hvm, hmi⟩
      · exact Or.inl h.symm
      · exact Or.inr (hdeg i hi v j hvi.symm hij).symm
      · have hm : m ∈ compSet G v := mem_compSet.2 hvm.reachable
        exact Or.inl (hdeg m hm v i hvm.symm hmi).symm

/-- The list of the component vertex sets. -/
def compList (G : SimpleGraph V) [DecidableRel G.Adj] : List (Finset V) :=
  (Finset.univ.image (compSet G)).toList

theorem compList_disjoint (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ k k' : Fin (compList G).length, k ≠ k' →
      Disjoint (blk (compList G) k) (blk (compList G) k') := by
  intro k k' hkk'
  have hnd : (compList G).Nodup := Finset.nodup_toList _
  have hk : blk (compList G) k = (compList G)[(k : ℕ)] := by
    unfold blk; rw [List.getD_eq_getElem _ _ k.2]
  have hk' : blk (compList G) k' = (compList G)[(k' : ℕ)] := by
    unfold blk; rw [List.getD_eq_getElem _ _ k'.2]
  have hne : blk (compList G) k ≠ blk (compList G) k' := by
    rw [hk, hk']
    intro h
    exact hkk' (Fin.ext ((hnd.getElem_inj_iff).1 h))
  obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (Finset.mem_toList.1 (blk_mem (l := compList G) k.2))
  obtain ⟨v', -, hv'⟩ := Finset.mem_image.1 (Finset.mem_toList.1 (blk_mem (l := compList G) k'.2))
  rw [Finset.disjoint_left]
  intro u hu hu'
  apply hne
  rw [← hv, ← hv'] at *
  ext p
  simp only [mem_compSet] at *
  constructor
  · intro h; exact hu'.trans (hu.symm.trans h)
  · intro h; exact hu.trans (hu'.symm.trans h)

theorem compList_cover (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ i j, G.Adj i j → ∃ k : Fin (compList G).length,
      i ∈ blk (compList G) k ∧ j ∈ blk (compList G) k := by
  intro i j h
  have hmem : compSet G i ∈ compList G :=
    Finset.mem_toList.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
  obtain ⟨k, hk, hkB⟩ := exists_blk_of_mem hmem
  refine ⟨⟨k, hk⟩, ?_, ?_⟩ <;> simp only [hkB, mem_compSet]
  · exact SimpleGraph.Reachable.refl i
  · exact h.reachable

theorem compList_mem (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (compList G).length) :
    ∃ v, blk (compList G) k = compSet G v := by
  obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (Finset.mem_toList.1 (blk_mem (l := compList G) k.2))
  exact ⟨v, hv.symm⟩

end PSDPowered
