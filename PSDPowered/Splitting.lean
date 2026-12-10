/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.Basic

/-!
# PSD splitting at cut vertices (Paper III, Lemma 5.1)

We work with Gram vectors in `ℝ^V`. A list of vertex sets `l = [B₁, …, B_m]` is *tree-like*
(`PSDPowered.TreeLike`) when each `B_k` meets the union of the later sets in at most one vertex.
The blocks of a finite graph, listed from the leaves of its block-cut forest towards the roots,
form such a list; the splitting below uses only this property (no chordality, no
two-connectivity), exactly as in the proof of Lemma 5.1.

* `PSDPowered.split_two`: if `P ∪ Q = V` and the vectors on `P \ Q` are orthogonal to those on
  `Q \ P`, then `w = a + c` with `a` supported on `P`, `c` supported on `Q`, and
  `⟪w i, w j⟫ = ⟪a i, a j⟫ + ⟪c i, c j⟫` (projection onto the span of `w (P \ Q)`).
* `PSDPowered.split_treeLike`: **Lemma 5.1.** For a tree-like list `l`, if `⟪w i, w j⟫ = 0`
  whenever `i ≠ j` lie in no common member of `l`, then the Gram matrix of `w` is a sum of the
  Gram matrices of families `a k` supported on the `k`-th member of `l`, plus a diagonal part.
* `PSDPowered.posSemidef_split_treeLike`: the same statement for PSD matrices.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vectors of `ℝ^V`. -/
abbrev Vec (V : Type*) := EuclideanSpace ℝ V

/-- The union of a list of vertex sets. -/
def unionOf (l : List (Finset V)) : Finset V := l.toFinset.biUnion id

theorem mem_unionOf {l : List (Finset V)} {i : V} : i ∈ unionOf l ↔ ∃ B ∈ l, i ∈ B := by
  simp [unionOf]

/-- A list of vertex sets in which every member meets the union of the later members in at most
one vertex (an elimination order of a block-cut forest). -/
def TreeLike : List (Finset V) → Prop
  | [] => True
  | B :: l => TreeLike l ∧ (B ∩ unionOf l).card ≤ 1

/-- The `k`-th member of a list of vertex sets (empty out of range). -/
def blk (l : List (Finset V)) (k : ℕ) : Finset V := l.getD k ∅

@[simp] theorem blk_cons_zero (B : Finset V) (l : List (Finset V)) : blk (B :: l) 0 = B := rfl

@[simp] theorem blk_cons_succ (B : Finset V) (l : List (Finset V)) (k : ℕ) :
    blk (B :: l) (k + 1) = blk l k := rfl

theorem blk_mem {l : List (Finset V)} {k : ℕ} (hk : k < l.length) : blk l k ∈ l := by
  unfold blk
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

theorem blk_of_length_le {l : List (Finset V)} {k : ℕ} (hk : l.length ≤ k) : blk l k = ∅ := by
  unfold blk
  rw [List.getD_eq_default _ _ hk]

theorem exists_blk_of_mem {l : List (Finset V)} {B : Finset V} (hB : B ∈ l) :
    ∃ k < l.length, blk l k = B := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hB
  exact ⟨k, hk, by unfold blk; rw [List.getD_eq_getElem _ _ hk]⟩

/-- Distinct positions of a tree-like list share at most one vertex. -/
theorem treeLike_inter_card_le_one {l : List (Finset V)} (hl : TreeLike l) {k k' : ℕ}
    (hk : k < l.length) (hk' : k' < l.length) (hne : k ≠ k') :
    (blk l k ∩ blk l k').card ≤ 1 := by
  induction l generalizing k k' with
  | nil => simp at hk
  | cons B l ih =>
    obtain ⟨hl, hB⟩ := hl
    have key : ∀ m, m < l.length → (B ∩ blk l m).card ≤ 1 := fun m hm =>
      (Finset.card_le_card (Finset.inter_subset_inter_left
        (fun i hi => mem_unionOf.2 ⟨_, blk_mem hm, hi⟩))).trans hB
    rcases k with _ | k <;> rcases k' with _ | k'
    · exact absurd rfl hne
    · simpa using key k' (by simpa using hk')
    · simpa [Finset.inter_comm] using key k (by simpa using hk)
    · simpa using ih hl (by simpa using hk) (by simpa using hk') (by omega)

/-- **Two-piece splitting.** If every vertex lies in `P` or `Q` and the vectors on `P \ Q` are
orthogonal to those on `Q \ P`, then `w = a + c` with `a` supported on `P`, `c` supported on `Q`,
and the Gram matrix of `w` is the sum of those of `a` and `c`. -/
theorem split_two (w : V → Vec V) (P Q : Finset V) (hcov : ∀ i, i ∈ P ∨ i ∈ Q)
    (horth : ∀ i j, i ∈ P → i ∉ Q → j ∈ Q → j ∉ P → ⟪w i, w j⟫_ℝ = 0) :
    ∃ a c : V → Vec V, (∀ i, i ∉ P → a i = 0) ∧ (∀ i, i ∉ Q → c i = 0) ∧
      ∀ i j, ⟪w i, w j⟫_ℝ = ⟪a i, a j⟫_ℝ + ⟪c i, c j⟫_ℝ := by
  classical
  set K : Submodule ℝ (Vec V) := Submodule.span ℝ (w '' {i | i ∈ P ∧ i ∉ Q}) with hK
  let a : V → Vec V := fun i =>
    if i ∈ P ∧ i ∉ Q then w i else if i ∈ P ∧ i ∈ Q then K.starProjection (w i) else 0
  let c : V → Vec V := fun i =>
    if i ∈ Q ∧ i ∉ P then w i else if i ∈ P ∧ i ∈ Q then w i - K.starProjection (w i) else 0
  have hsum : ∀ i, w i = a i + c i := by
    intro i
    by_cases hP : i ∈ P <;> by_cases hQ : i ∈ Q <;> simp [a, c, hP, hQ]
    rcases hcov i with h | h <;> contradiction
  have haK : ∀ i, a i ∈ K := by
    intro i
    by_cases hP : i ∈ P <;> by_cases hQ : i ∈ Q <;> simp only [a, hP, hQ, not_true_eq_false,
      not_false_eq_true, and_self, and_true, and_false, if_true, if_false]
    · exact K.starProjection_apply_mem _
    · exact Submodule.subset_span ⟨i, ⟨hP, hQ⟩, rfl⟩
    · exact K.zero_mem
    · exact K.zero_mem
  have hcK : ∀ j, ∀ x ∈ K, ⟪x, c j⟫_ℝ = 0 := by
    intro j x hx
    by_cases hP : j ∈ P <;> by_cases hQ : j ∈ Q <;> simp only [c, hP, hQ, not_true_eq_false,
      not_false_eq_true, and_self, and_true, and_false, if_true, if_false, inner_zero_right]
    · rw [real_inner_comm]; exact K.starProjection_inner_eq_zero _ _ hx
    · -- `j ∈ Q \ P`: `w j` is orthogonal to the generators of `K`
      have hle : K ≤ (ℝ ∙ w j)ᗮ := by
        rw [hK, Submodule.span_le]
        rintro _ ⟨u, ⟨huP, huQ⟩, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
        exact horth u j huP huQ hQ hP
      have := hle hx
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm] at this
      exact this
  refine ⟨a, c, ?_, ?_, ?_⟩
  · intro i hi; simp [a, hi]
  · intro i hi; simp [c, hi]
  · intro i j
    rw [hsum i, hsum j, inner_add_left, inner_add_right, inner_add_right,
      hcK j _ (haK i), real_inner_comm (a j) (c i), hcK i _ (haK j)]
    ring

/-- **Lemma 5.1 (PSD splitting), Gram form.** Let `l` be tree-like and suppose
`⟪w i, w j⟫ = 0` whenever `i ≠ j` lie in no common member of `l`. Then there are families
`a k` supported on the `k`-th member of `l` and a pairwise orthogonal family `D` with
`⟪w i, w j⟫ = ⟪D i, D j⟫ + ∑_{k < |l|} ⟪a k i, a k j⟫`. -/
theorem split_treeLike (l : List (Finset V)) (hl : TreeLike l) (w : V → Vec V)
    (horth : ∀ i j, i ≠ j → (∀ B ∈ l, ¬ (i ∈ B ∧ j ∈ B)) → ⟪w i, w j⟫_ℝ = 0) :
    ∃ (D : V → Vec V) (a : ℕ → V → Vec V),
      (∀ k i, i ∉ blk l k → a k i = 0) ∧ (∀ i j, i ≠ j → ⟪D i, D j⟫_ℝ = 0) ∧
      ∀ i j, ⟪w i, w j⟫_ℝ = ⟪D i, D j⟫_ℝ + ∑ k ∈ Finset.range l.length, ⟪a k i, a k j⟫_ℝ := by
  classical
  induction l generalizing w with
  | nil =>
    refine ⟨w, fun _ _ => 0, fun _ _ _ => rfl, fun i j hij => horth i j hij (by simp), ?_⟩
    intro i j; simp
  | cons B l ih =>
    obtain ⟨hl, hB⟩ := hl
    set P : Finset V := Finset.univ.filter (fun i => i ∉ B ∨ i ∈ unionOf l) with hPdef
    have hcov : ∀ i, i ∈ P ∨ i ∈ B := by
      intro i; by_cases h : i ∈ B
      · exact Or.inr h
      · exact Or.inl (by simp [hPdef, h])
    -- two vertices of `B ∩ P` coincide
    have hBP : ∀ i j, i ∈ B → i ∈ P → j ∈ B → j ∈ P → i = j := by
      intro i j hiB hiP hjB hjP
      have hi : i ∈ B ∩ unionOf l := by
        simp only [hPdef, Finset.mem_filter, Finset.mem_univ, true_and] at hiP
        exact Finset.mem_inter.2 ⟨hiB, hiP.resolve_left (not_not.2 hiB)⟩
      have hj : j ∈ B ∩ unionOf l := by
        simp only [hPdef, Finset.mem_filter, Finset.mem_univ, true_and] at hjP
        exact Finset.mem_inter.2 ⟨hjB, hjP.resolve_left (not_not.2 hjB)⟩
      exact Finset.card_le_one.1 hB i hi j hj
    have horth2 : ∀ i j, i ∈ P → i ∉ B → j ∈ B → j ∉ P → ⟪w i, w j⟫_ℝ = 0 := by
      intro i j hiP hiB hjB hjP
      refine horth i j (by rintro rfl; exact hiB hjB) ?_
      intro C hC ⟨hiC, hjC⟩
      rcases List.mem_cons.1 hC with rfl | hC
      · exact hiB hiC
      · exact hjP (by simp [hPdef, mem_unionOf.2 ⟨C, hC, hjC⟩])
    obtain ⟨a0, c, ha0, hc, hsplit⟩ := split_two w P B hcov horth2
    have horth0 : ∀ i j, i ≠ j → (∀ C ∈ l, ¬ (i ∈ C ∧ j ∈ C)) → ⟪a0 i, a0 j⟫_ℝ = 0 := by
      intro i j hij hnot
      by_cases hiP : i ∈ P
      · by_cases hjP : j ∈ P
        · have hcc : ⟪c i, c j⟫_ℝ = 0 := by
            by_cases hiB : i ∈ B
            · by_cases hjB : j ∈ B
              · exact absurd (hBP i j hiB hiP hjB hjP) hij
              · rw [hc j hjB, inner_zero_right]
            · rw [hc i hiB, inner_zero_left]
          have hww : ⟪w i, w j⟫_ℝ = 0 := by
            refine horth i j hij ?_
            intro C hC ⟨hiC, hjC⟩
            rcases List.mem_cons.1 hC with rfl | hC
            · exact hij (hBP i j hiC hiP hjC hjP)
            · exact hnot C hC ⟨hiC, hjC⟩
          have := hsplit i j
          linarith
        · rw [ha0 j hjP, inner_zero_right]
      · rw [ha0 i hiP, inner_zero_left]
    obtain ⟨D, a, ha, hD, hrep⟩ := ih hl a0 horth0
    refine ⟨D, fun k => if k = 0 then c else a (k - 1), ?_, hD, ?_⟩
    · intro k i hi
      rcases k with _ | k
      · simpa using hc i (by simpa using hi)
      · simpa using ha k i (by simpa using hi)
    · intro i j
      rw [List.length_cons, Finset.sum_range_succ', hsplit i j, hrep i j]
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, if_true]
      ring

/-- **Lemma 5.1 (PSD splitting), matrix form.** If `X ⪰ 0`, `l` is tree-like, and `X i j = 0`
whenever `i ≠ j` lie in no common member of `l`, then `X = Δ + ∑_k X_k` with `Δ` a nonnegative
diagonal matrix and each `X_k ⪰ 0` supported on the `k`-th member of `l`. -/
theorem posSemidef_split_treeLike (l : List (Finset V)) (hl : TreeLike l) {X : Matrix V V ℝ}
    (hX : X.PosSemidef) (hsupp : ∀ i j, i ≠ j → (∀ B ∈ l, ¬ (i ∈ B ∧ j ∈ B)) → X i j = 0) :
    ∃ (δ : V → ℝ) (Xs : ℕ → Matrix V V ℝ), (∀ i, 0 ≤ δ i) ∧
      (∀ k, (Xs k).PosSemidef) ∧ (∀ k i j, (i ∉ blk l k ∨ j ∉ blk l k) → Xs k i j = 0) ∧
      X = diagonal δ + ∑ k ∈ Finset.range l.length, Xs k := by
  obtain ⟨w, hw⟩ := exists_gram_of_posSemidef hX
  obtain ⟨D, a, ha, hD, hrep⟩ :=
    split_treeLike l hl w (fun i j hij h => (hw i j) ▸ hsupp i j hij h)
  refine ⟨fun i => ⟪D i, D i⟫_ℝ, fun k => gram (a k), fun i => real_inner_self_nonneg,
    fun k => gram_posSemidef _, ?_, ?_⟩
  · intro k i j h
    rcases h with h | h <;> simp [gram, ha k _ h]
  · ext i j
    rw [hw, hrep, Matrix.add_apply, Matrix.sum_apply]
    congr 1
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij, hD i j hij]

end PSDPowered
