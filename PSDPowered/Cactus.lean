/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.Splitting
public import PSDPowered.CycleChain
public import PSDPowered.CycleObstruction
public import PSDPowered.BlockAssignment

/-!
# Exponent one on cactus graphs: the fixed signing (Paper III, §4.3, sufficiency)

A *cactus cover* (`PSDPowered.CactusCover`) of `G` is a tree-like list of vertex sets covering
every edge in which every member has at most two vertices or is the vertex set of an induced
cycle `v₀ v₁ ⋯ v_m v₀` (`PSDPowered.IsCycleSet`). This is the block decomposition of a cactus in a
leaf-first order (blocks that are single vertices, edges or cycles); `PSDPowered.IsCactus`.

The fixed signing `σ` (`PSDPowered.cactusSign`) gives the closing pair `v_m v₀` of every cycle the
sign `+1` and every other pair the sign `-1`; the sign product around a cycle of length `ℓ` is
`(-1)^(ℓ-1)`, as in the paper. **Claim:** a nonnegative edge vector belongs to `Q₁(G)` iff the
correction with entries `σ_e x_e` is feasible. Proof: split `I + A` along the cover
(Lemma 5.1, `posSemidef_split_treeLike`); on each block, replacing the off-diagonal entries `M_ij`
by `σ_ij |M_ij|` keeps the block PSD (`PSDPowered.posSemidef_signAbs_block`). For a cycle this is
the switching argument: after switching along the path `v₀ ⋯ v_m` all path entries are `-|M|`;
if the closing entry then has sign `+`, the signed block is a switching of `M`; otherwise every
off-diagonal entry is `-|M|` and `y ↦ |y|` bounds the signed quadratic form from below by the
original one (`PSDPowered.posSemidef_signAbs`). The paper argues with principal minors; this is
the same comparison at the level of quadratic forms. With the signing fixed, `Q₁(G)` is the
nonnegative part of a spectrahedron, hence convex (`PSDPowered.convex_powerImage_one_of_cactus`).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Cactus covers -/

/-- `B` is the vertex set of the induced cycle `v 0 – v 1 – ⋯ – v m – v 0` (`m ≥ 2`). -/
def IsCycleSet (G : SimpleGraph V) (B : Finset V) (v : ℕ → V) (m : ℕ) : Prop :=
  2 ≤ m ∧ (∀ i j, i ≤ m → j ≤ m → v i = v j → i = j) ∧ (∀ p, p ∈ B ↔ ∃ i, i ≤ m ∧ v i = p) ∧
    ∀ i j, i ≤ m → j ≤ m → (G.Adj (v i) (v j) ↔ Consec m i j)

/-- A **cactus cover**: a tree-like list of vertex sets covering every edge, each member having at
most two vertices or carrying an induced cycle (the blocks of a cactus, leaf-first). -/
structure CactusCover (G : SimpleGraph V) where
  /-- The blocks, in a leaf-first order. -/
  l : List (Finset V)
  treeLike : TreeLike l
  cover : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B
  /-- The cyclic order of a cycle block. -/
  seq : Finset V → ℕ → V
  /-- The length minus one of a cycle block. -/
  len : Finset V → ℕ
  piece : ∀ B ∈ l, B.card ≤ 2 ∨ IsCycleSet G B (seq B) (len B)

/-- `G` is a cactus: its blocks are single vertices, edges or cycles. -/
def IsCactus (G : SimpleGraph V) : Prop := Nonempty (CactusCover G)

/-- Two members of a tree-like list sharing two distinct vertices coincide. -/
theorem treeLike_eq_of_two {l : List (Finset V)} (hl : TreeLike l) {B B' : Finset V}
    (hB : B ∈ l) (hB' : B' ∈ l) {i j : V} (hij : i ≠ j) (hi : i ∈ B) (hj : j ∈ B)
    (hi' : i ∈ B') (hj' : j ∈ B') : B = B' := by
  obtain ⟨k, hk, rfl⟩ := exists_blk_of_mem hB
  obtain ⟨k', hk', rfl⟩ := exists_blk_of_mem hB'
  by_contra hne
  have hkk : k ≠ k' := fun h => hne (h ▸ rfl)
  have := treeLike_inter_card_le_one hl hk hk' hkk
  exact hij (Finset.card_le_one.1 this i (Finset.mem_inter.2 ⟨hi, hi'⟩) j
    (Finset.mem_inter.2 ⟨hj, hj'⟩))

open Classical in
/-- The fixed signing: `+1` on the closing pair `v_m v₀` of every cycle block, `-1` otherwise. -/
def cactusSign {G : SimpleGraph V} (C : CactusCover G) (i j : V) : ℝ :=
  if ∃ B ∈ C.l, IsCycleSet G B (C.seq B) (C.len B) ∧
      s(i, j) = s(C.seq B (C.len B), C.seq B 0) then 1 else -1

theorem cactusSign_symm {G : SimpleGraph V} (C : CactusCover G) (i j : V) :
    cactusSign C i j = cactusSign C j i := by
  unfold cactusSign
  have e : s(i, j) = s(j, i) := Sym2.eq_swap
  rw [e]

theorem cactusSign_cases {G : SimpleGraph V} (C : CactusCover G) (i j : V) :
    cactusSign C i j = 1 ∨ cactusSign C i j = -1 := by
  unfold cactusSign; split_ifs <;> simp

/-! ## The signing lemma -/

/-- Replace the off-diagonal entries `M_ij` by `σ_ij |M_ij|`. -/
def signAbs (σ : V → V → ℝ) (M : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j => if i = j then M i i else σ i j * |M i j|

/-- **Signing lemma.** If a switching `ε` turns every off-diagonal entry of `M ⪰ 0` either into
`σ_ij |M_ij|`, or into `-|M_ij|`, then the signed matrix is PSD. -/
theorem posSemidef_signAbs {M : Matrix V V ℝ} (hM : M.PosSemidef) {σ : V → V → ℝ}
    (hσ : ∀ i j, σ i j = σ j i) (hσ1 : ∀ i j, |σ i j| ≤ 1) {ε : V → ℝ}
    (hε : ∀ i, ε i ^ 2 = 1)
    (h : (∀ i j, i ≠ j → ε i * ε j * M i j = σ i j * |M i j|) ∨
      (∀ i j, i ≠ j → ε i * ε j * M i j = -|M i j|)) :
    (signAbs σ M).PosSemidef := by
  have hsym : ∀ i j, M i j = M j i := fun i j => by simpa using (hM.1.apply i j).symm
  have hq := (posSemidef_iff_quad.1 hM).2
  rw [posSemidef_iff_quad]
  refine ⟨IsHermitian.ext fun i j => ?_, fun y => ?_⟩
  · simp only [signAbs, star_trivial]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [if_neg (Ne.symm hij), if_neg hij, hσ j i, hsym j i]
  rcases h with h | h
  · have e : ∀ i j, y i * signAbs σ M i j * y j = (ε i * y i) * M i j * (ε j * y j) := by
      intro i j
      simp only [signAbs]
      split_ifs with hij
      · subst hij
        have := hε i
        linear_combination (-(y i ^ 2 * M i i)) * this
      · rw [← h i j hij]; ring
    simp only [e]
    exact hq _
  · calc (0 : ℝ) ≤ ∑ i, ∑ j, (ε i * |y i|) * M i j * (ε j * |y j|) := hq _
      _ ≤ ∑ i, ∑ j, y i * signAbs σ M i j * y j := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simp only [signAbs]
        split_ifs with hij
        · subst hij
          have := hε i
          have : (ε i * |y i|) * M i i * (ε i * |y i|) = y i * M i i * y i := by
            have h2 : |y i| * |y i| = y i * y i := abs_mul_abs_self (y i)
            linear_combination (M i i * |y i| * |y i|) * this + M i i * h2
          linarith
        · have e1 : (ε i * |y i|) * M i j * (ε j * |y j|) = -(|M i j| * (|y i| * |y j|)) := by
            have := h i j hij
            linear_combination (|y i| * |y j|) * this
          rw [e1]
          have h3 : |y i * (σ i j * |M i j|) * y j| ≤ |M i j| * (|y i| * |y j|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_abs]
            have := hσ1 i j
            have h0 : 0 ≤ |M i j| * (|y i| * |y j|) := by positivity
            nlinarith [abs_nonneg (y i), abs_nonneg (y j), abs_nonneg (M i j),
              abs_nonneg (σ i j)]
          linarith [neg_abs_le (y i * (σ i j * |M i j|) * y j)]

/-! ## Blocks -/

/-- **A block of a cactus cover stays PSD under the fixed signing.** -/
theorem posSemidef_signAbs_block {G : SimpleGraph V} (C : CactusCover G) {B : Finset V}
    (hB : B ∈ C.l) {M : Matrix V V ℝ} (hM : M.PosSemidef)
    (hsupp : ∀ i j, M i j ≠ 0 → i ∈ B ∧ j ∈ B)
    (hzero : ∀ i j, i ≠ j → ¬ G.Adj i j → M i j = 0) :
    (signAbs (cactusSign C) M).PosSemidef := by
  have hsym : ∀ i j, M i j = M j i := fun i j => by simpa using (hM.1.apply i j).symm
  have hσ := cactusSign_symm C
  have hσ1 : ∀ i j, |cactusSign C i j| ≤ 1 := fun i j => by
    rcases cactusSign_cases C i j with h | h <;> simp [h]
  have hσsq : ∀ i j, cactusSign C i j ^ 2 = 1 := fun i j => by
    rcases cactusSign_cases C i j with h | h <;> simp [h]
  have hout : ∀ i j, ¬ (i ∈ B ∧ j ∈ B) → M i j = 0 := fun i j h => by
    by_contra hne; exact h (hsupp i j hne)
  rcases C.piece B hB with hcard | hcyc
  · -- at most two vertices
    by_cases h2 : ∃ p q, p ≠ q ∧ p ∈ B ∧ q ∈ B
    · obtain ⟨p, q, hpq, hp, hq⟩ := h2
      have hBpq : ∀ t ∈ B, t = p ∨ t = q := by
        intro t ht
        by_contra hc
        push Not at hc
        have : ({p, q, t} : Finset V) ⊆ B := by
          intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl <;> assumption
        have h3 : ({p, q, t} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hpq, Ne.symm hc.1]),
            Finset.card_pair (Ne.symm hc.2)]
        have := Finset.card_le_card this
        omega
      let ε : V → ℝ := fun t => if t = q then cactusSign C p q * sgn (M p q) else 1
      refine posSemidef_signAbs hM hσ hσ1 (ε := ε) (fun t => ?_) (Or.inl fun i j hij => ?_)
      · simp only [ε]; split_ifs
        · rw [mul_pow, hσsq, sgn_sq, one_mul]
        · norm_num
      · by_cases hIJ : i ∈ B ∧ j ∈ B
        · rcases hBpq i hIJ.1 with rfl | rfl <;> rcases hBpq j hIJ.2 with rfl | rfl
          · exact absurd rfl hij
          · simp only [ε, if_neg hpq, if_pos rfl]
            have := sgn_mul_self (M i j)
            linear_combination cactusSign C i j * this
          · simp only [ε, if_neg hpq, if_pos rfl]
            rw [hσ i j, hsym i j]
            have := sgn_mul_self (M j i)
            linear_combination cactusSign C j i * this
          · exact absurd rfl hij
        · rw [hout i j hIJ]; simp
    · push Not at h2
      refine posSemidef_signAbs hM hσ hσ1 (ε := fun _ => 1) (fun _ => by norm_num)
        (Or.inl fun i j hij => ?_)
      by_cases hIJ : i ∈ B ∧ j ∈ B
      · exact absurd (h2 i j hij hIJ.1) (not_not.2 hIJ.2)
      · rw [hout i j hIJ]; simp
  · -- a cycle block
    obtain ⟨hm, hinj, hmem, hadj⟩ := hcyc
    set v := C.seq B
    set m := C.len B
    set c : ℕ → ℝ := fun k => M (v k) (v (k + 1)) with hcdef
    have hex : ∀ p ∈ B, ∃ i, i ≤ m ∧ v i = p := fun p hp => (hmem p).1 hp
    let ε : V → ℝ := fun p =>
      if h : ∃ i, i ≤ m ∧ v i = p then signSeq c (Nat.find h) else 1
    have hεv : ∀ i, i ≤ m → ε (v i) = signSeq c i := by
      intro i hi
      have h : ∃ k, k ≤ m ∧ v k = v i := ⟨i, hi, rfl⟩
      simp only [ε, dif_pos h]
      have hs := Nat.find_spec h
      rw [hinj _ _ hs.1 hi hs.2]
    have hεsq : ∀ p, ε p ^ 2 = 1 := by
      intro p; simp only [ε]; split_ifs
      · exact signSeq_sq c _
      · norm_num
    -- signs on cycle pairs
    have hclose : ∀ i j, cactusSign C i j = 1 → i ∈ B → j ∈ B → i ≠ j →
        s(i, j) = s(v m, v 0) := by
      intro i j h hi hj hij
      unfold cactusSign at h
      split_ifs at h with hh
      · obtain ⟨B', hB', hcyc', hs⟩ := hh
        have hv' : C.seq B' (C.len B') ∈ B' := ((hcyc'.2.2.1) _).2 ⟨_, le_rfl, rfl⟩
        have hv0 : C.seq B' 0 ∈ B' := ((hcyc'.2.2.1) _).2 ⟨0, Nat.zero_le _, rfl⟩
        have hiB' : i ∈ B' ∧ j ∈ B' := by
          rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hv', hv0⟩
          · exact ⟨hv0, hv'⟩
        have := treeLike_eq_of_two C.treeLike hB hB' hij hi hj hiB'.1 hiB'.2
        subst this
        exact hs
      · norm_num at h
    have hpath : ∀ k, k < m → cactusSign C (v k) (v (k + 1)) = -1 := by
      intro k hk
      rcases cactusSign_cases C (v k) (v (k + 1)) with h | h
      · exfalso
        have hk1 : v k ≠ v (k + 1) := fun h' => by
          have := hinj _ _ hk.le hk h'; omega
        have hs := hclose _ _ h ((hmem _).2 ⟨k, hk.le, rfl⟩) ((hmem _).2 ⟨k + 1, hk, rfl⟩) hk1
        rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := hinj _ _ hk.le le_rfl h1; omega
        · have := hinj _ _ hk.le (Nat.zero_le _) h1
          have := hinj _ _ hk le_rfl h2
          omega
      · exact h
    have hcl : cactusSign C (v m) (v 0) = 1 := by
      have hex' : ∃ B' ∈ C.l, IsCycleSet G B' (C.seq B') (C.len B') ∧
          s(v m, v 0) = s(C.seq B' (C.len B'), C.seq B' 0) :=
        ⟨B, hB, ⟨hm, hinj, hmem, hadj⟩, rfl⟩
      unfold cactusSign
      rw [if_pos hex']
    have hpair : ∀ a b, a ≤ m → b ≤ m → a ≠ b →
        Consec m a b ∧ ¬ ((a = 0 ∧ b = m) ∨ (a = m ∧ b = 0)) →
        ε (v a) * ε (v b) * M (v a) (v b) = -|M (v a) (v b)| ∧
          cactusSign C (v a) (v b) = -1 := by
      intro a b ha hb _ ⟨hc, hnc⟩
      rcases hc with rfl | rfl | h | h
      · refine ⟨?_, hpath a (by omega)⟩
        rw [hεv a ha, hεv (a + 1) hb]
        exact signSeq_succ c a
      · refine ⟨?_, by rw [hσ]; exact hpath b (by omega)⟩
        rw [hεv (b + 1) ha, hεv b hb, hsym]
        have := signSeq_succ c b
        simp only [c] at this
        linear_combination this
      · exact absurd (Or.inl h) hnc
      · exact absurd (Or.inr h) hnc
    -- the closing value after switching
    set s := ε (v m) * ε (v 0) * M (v m) (v 0) with hsdef
    have hεabs : ∀ p, |ε p| = 1 := by
      intro p
      have h := sq_abs (ε p)
      rw [hεsq] at h
      exact le_antisymm (by nlinarith [abs_nonneg (ε p)]) (by nlinarith [abs_nonneg (ε p)])
    have habsM : |M (v m) (v 0)| = |s| := by
      rw [hsdef, abs_mul, abs_mul, hεabs, hεabs, one_mul, one_mul]
    have key : ∀ i j, i ≠ j →
        (ε i * ε j * M i j = -|M i j| ∧ cactusSign C i j = -1) ∨
        (cactusSign C i j = 1 ∧ ε i * ε j * M i j = s ∧ |M i j| = |s|) ∨ M i j = 0 := by
      intro i j hij
      by_cases hIJ : i ∈ B ∧ j ∈ B
      · obtain ⟨a, ha, rfl⟩ := hex i hIJ.1
        obtain ⟨b, hb, rfl⟩ := hex j hIJ.2
        have hab : a ≠ b := fun h => hij (h ▸ rfl)
        by_cases hG : G.Adj (v a) (v b)
        · have hc := (hadj a b ha hb).1 hG
          by_cases hcl' : (a = 0 ∧ b = m) ∨ (a = m ∧ b = 0)
          · right; left
            rcases hcl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨by rw [hσ, hcl], ?_, by rw [hsym, habsM]⟩
              rw [hsdef, hsym]; ring
            · exact ⟨hcl, rfl, habsM⟩
          · left
            exact hpair a b ha hb hab ⟨hc, hcl'⟩
        · right; right; exact hzero _ _ hij hG
      · right; right; exact hout i j hIJ
    by_cases hs0 : 0 ≤ s
    · refine posSemidef_signAbs hM hσ hσ1 hεsq (Or.inl fun i j hij => ?_)
      rcases key i j hij with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | h0
      · rw [h1, h2]; ring
      · rw [h1, h2, h3, abs_of_nonneg hs0, one_mul]
      · rw [h0]; simp
    · push Not at hs0
      refine posSemidef_signAbs hM hσ hσ1 hεsq (Or.inr fun i j hij => ?_)
      rcases key i j hij with ⟨h1, -⟩ | ⟨-, h2, h3⟩ | h0
      · exact h1
      · rw [h2, h3, abs_of_neg hs0, neg_neg]
      · rw [h0]; simp

/-! ## Assembly -/

/-- **The fixed signing preserves feasibility on a cactus.** If `X ⪰ 0` vanishes off the edges
and the diagonal, so does its signed version `σ_ij |X_ij|`, which is PSD. -/
theorem posSemidef_signAbs_cactus {G : SimpleGraph V} (C : CactusCover G) {X : Matrix V V ℝ}
    (hX : X.PosSemidef) (hXz : ∀ i j, i ≠ j → ¬ G.Adj i j → X i j = 0) :
    (signAbs (cactusSign C) X).PosSemidef := by
  have hsupp : ∀ i j, i ≠ j → (∀ B ∈ C.l, ¬ (i ∈ B ∧ j ∈ B)) → X i j = 0 := by
    intro i j hij hnot
    refine hXz i j hij fun hadj => ?_
    obtain ⟨B, hB, hiB, hjB⟩ := C.cover i j hadj
    exact hnot B hB ⟨hiB, hjB⟩
  obtain ⟨δ, Xs, hδ, hXs, hXsupp, hXeq⟩ := posSemidef_split_treeLike C.l C.treeLike hX hsupp
  -- off-diagonal entries live in a single block
  have hother : ∀ i j, i ≠ j → ∀ k ∈ Finset.range C.l.length, ∀ k' ∈ Finset.range C.l.length,
      k' ≠ k → (i ∈ blk C.l k ∧ j ∈ blk C.l k) → Xs k' i j = 0 := by
    intro i j hij k hk k' hk' hkk' hIJ
    refine hXsupp k' i j ?_
    by_contra hc
    push Not at hc
    have := treeLike_inter_card_le_one C.treeLike (Finset.mem_range.1 hk')
      (Finset.mem_range.1 hk) hkk'
    exact hij (Finset.card_le_one.1 this i (Finset.mem_inter.2 ⟨hc.1, hIJ.1⟩) j
      (Finset.mem_inter.2 ⟨hc.2, hIJ.2⟩))
  have hsingle : ∀ i j, i ≠ j → ∀ k ∈ Finset.range C.l.length,
      (i ∈ blk C.l k ∧ j ∈ blk C.l k) → X i j = Xs k i j := by
    intro i j hij k hk hIJ
    rw [hXeq, Matrix.add_apply, diagonal_apply_ne _ hij, zero_add, Matrix.sum_apply,
      Finset.sum_eq_single k (fun k' hk' hkk' => hother i j hij k hk k' hk' hkk' hIJ)
        (fun h => absurd hk h)]
  have hnone : ∀ i j, i ≠ j → (¬ ∃ k ∈ Finset.range C.l.length, i ∈ blk C.l k ∧ j ∈ blk C.l k) →
      X i j = 0 ∧ ∀ k, Xs k i j = 0 := by
    intro i j hij hn
    push Not at hn
    have hk0 : ∀ k, Xs k i j = 0 := by
      intro k
      refine hXsupp k i j ?_
      by_cases hk : k < C.l.length
      · by_contra hc
        push Not at hc
        exact hn k (Finset.mem_range.2 hk) hc.1 hc.2
      · left; rw [blk_of_length_le (not_lt.1 hk)]; exact Finset.notMem_empty i
    refine ⟨hsupp i j hij fun B hB hIJ => ?_, hk0⟩
    obtain ⟨k, hk, rfl⟩ := exists_blk_of_mem hB
    exact hn k (Finset.mem_range.2 hk) hIJ.1 hIJ.2
  have hEq : signAbs (cactusSign C) X =
      diagonal δ + ∑ k ∈ Finset.range C.l.length, signAbs (cactusSign C) (Xs k) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sum_apply]
    by_cases hij : i = j
    · subst hij
      have : X i i = δ i + ∑ k ∈ Finset.range C.l.length, Xs k i i := by
        rw [hXeq, Matrix.add_apply, Matrix.sum_apply, diagonal_apply_eq]
      simp only [signAbs, if_true, diagonal_apply_eq]
      exact this
    · simp only [signAbs, if_neg hij, diagonal_apply_ne _ hij, zero_add]
      by_cases hk : ∃ k ∈ Finset.range C.l.length, i ∈ blk C.l k ∧ j ∈ blk C.l k
      · obtain ⟨k, hk, hIJ⟩ := hk
        rw [Finset.sum_eq_single k (fun k' hk' hkk' => by
            rw [hother i j hij k hk k' hk' hkk' hIJ, abs_zero, mul_zero])
          (fun h => absurd hk h), hsingle i j hij k hk hIJ]
      · obtain ⟨h1, h2⟩ := hnone i j hij hk
        simp [h1, h2]
  rw [hEq]
  refine (PosSemidef.diagonal fun i => hδ i).add (posSemidef_sum _ fun k hk => ?_)
  refine posSemidef_signAbs_block C (blk_mem (Finset.mem_range.1 hk)) (hXs k)
    (fun i j hne => ?_) (fun i j hij hG => ?_)
  · by_contra hc
    exact hne (hXsupp k i j (not_and_or.1 hc))
  · by_cases hIJ : i ∈ blk C.l k ∧ j ∈ blk C.l k
    · rw [← hsingle i j hij k hk hIJ]; exact hXz i j hij hG
    · exact hXsupp k i j (not_and_or.1 hIJ)

/-- The signed correction `σ_ij |A_ij|` (zero on the diagonal). -/
def signedCorr (σ : V → V → ℝ) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  fun i j => if i = j then 0 else σ i j * |A i j|

theorem one_add_signedCorr {G : SimpleGraph V} {σ : V → V → ℝ} {A : Matrix V V ℝ}
    (hA : Feasible G A) : 1 + signedCorr σ A = signAbs σ (1 + A) := by
  ext i j
  simp only [signedCorr, signAbs, Matrix.add_apply, one_apply]
  by_cases hij : i = j
  · subst hij; simp [hA.2.2 i i (G.loopless.irrefl i)]
  · simp [hij]

theorem feasible_signedCorr {G : SimpleGraph V} (C : CactusCover G) {A : Matrix V V ℝ}
    (hA : Feasible G A) : Feasible G (signedCorr (cactusSign C) A) := by
  have hsym : ∀ i j, A i j = A j i := fun i j => by simpa using (hA.1.apply i j).symm
  refine ⟨IsHermitian.ext fun i j => ?_, ?_, fun i j h => ?_⟩
  · simp only [signedCorr, star_trivial]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [if_neg (Ne.symm hij), if_neg hij, cactusSign_symm C j i, hsym j i]
  · rw [one_add_signedCorr hA]
    refine posSemidef_signAbs_cactus C hA.2.1 fun i j hij hG => ?_
    rw [Matrix.add_apply, one_apply_ne hij, zero_add]
    exact hA.2.2 i j hG
  · simp only [signedCorr]
    split_ifs
    · rfl
    · rw [hA.2.2 i j h, abs_zero, mul_zero]

/-- **Theorem 4.1, row `r = 1`, sufficiency.** On a cactus, `Q₁(G)` is convex. -/
theorem convex_powerImage_one_of_cactus (G : SimpleGraph V) (hG : IsCactus G) :
    Convex ℝ (powerImage G 1) := by
  obtain ⟨C⟩ := hG
  rintro x ⟨A, hA, hx⟩ y ⟨A', hA', hy⟩ a b ha hb hab
  obtain ⟨S, hSdef⟩ : ∃ S, S = signedCorr (cactusSign C) A := ⟨_, rfl⟩
  obtain ⟨S', hS'def⟩ : ∃ S', S' = signedCorr (cactusSign C) A' := ⟨_, rfl⟩
  have hS : Feasible G S := hSdef ▸ feasible_signedCorr C hA
  have hS' : Feasible G S' := hS'def ▸ feasible_signedCorr C hA'
  refine ⟨a • S + b • S', ⟨?_, ?_, fun i j h => ?_⟩, fun i j h => ?_⟩
  · exact IsHermitian.ext fun i j => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
      rw [symm_of_isHermitian hS.1 j i, symm_of_isHermitian hS'.1 j i]
  · have e : (1 : Matrix V V ℝ) + (a • S + b • S') = a • (1 + S) + b • (1 + S') := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rw [e]
    exact (hS.2.1.smul ha).add (hS'.2.1.smul hb)
  · simp [hS.2.2 i j h, hS'.2.2 i j h]
  · have hij : i ≠ j := G.ne_of_adj h
    have e1 : S i j = cactusSign C i j * |A i j| := by
      rw [hSdef]; simp only [signedCorr, if_neg hij]
    have e2 : S' i j = cactusSign C i j * |A' i j| := by
      rw [hS'def]; simp only [signedCorr, if_neg hij]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
    rw [hx i j h, hy i j h, e1, e2]
    simp only [Real.rpow_one]
    have hσ1 : |cactusSign C i j| = 1 := by
      rcases cactusSign_cases C i j with h | h <;> rw [h] <;> norm_num
    calc a * |A i j| + b * |A' i j| = |cactusSign C i j| * abs (a * |A i j| + b * |A' i j|) := by
          rw [hσ1, one_mul, abs_of_nonneg (add_nonneg (mul_nonneg ha (abs_nonneg (A i j)))
            (mul_nonneg hb (abs_nonneg (A' i j))))]
      _ = _ := by rw [← abs_mul]; congr 1; ring

end PSDPowered
