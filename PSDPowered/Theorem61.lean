/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.Theorem61Suff
public import PSDPowered.Blocks
public import PSDPowered.HighExponent

/-!
# Theorem 6.1 (Paper III): `H₂(G)` as the projection of the system (6.1)

* `PSDPowered.system61_sufficient`: a solution of (6.1) gives a point of `H₂(G)` (tree coupling
  of block states, Theorem 5.2).
* `PSDPowered.system61_necessary`: every point of `H₂(G)` solves (6.1): the solution set is
  convex and contains `U₂(G)` (Paper II on the triangle-free members, Proposition 2.2 on the
  triangles).
* `PSDPowered.theorem_6_1`: **Theorem 6.1** for a tree-like cover by triangle-free sets and
  triangles; `PSDPowered.theorem_6_1_blocks`: for the blocks of `G` (`PSDPowered.exists_blocks`),
  when every nonseparable vertex set is triangle-free or a triangle.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Sufficiency -/

theorem x_eq_triW {G : SimpleGraph V} {l : List (Finset V)} (hl : TreeLike l)
    (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B) {x p : G.edgeSet → ℝ}
    {lam : Fin l.length → ℝ} {W : Fin l.length → Matrix V V ℝ}
    (hX : ∀ i j (h : G.Adj i j), x (eIdx G h) = p (eIdx G h) + ∑ k, triW G l lam W i j k)
    {k : Fin l.length} {i j : V} (h : G.Adj i j) (hi : i ∈ blk l k) (hj : j ∈ blk l k) :
    x (eIdx G h) = p (eIdx G h) + triW G l lam W i j k := by
  obtain ⟨k', -, -, hu⟩ := unique_blk hl hcov h
  have hk : k = k' := hu k hi hj
  subst hk
  rw [hX, Finset.sum_eq_single k (fun k'' _ hne => ?_) (by simp)]
  unfold triW
  rw [if_neg]
  rintro ⟨-, h1, h2⟩
  exact hne (hu k'' h1 h2)

theorem extB_toBlock (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (p : G.edgeSet → ℝ) : extB G B (toBlock G B p) = restrictVec G B p := by
  refine edge_funext fun i j h => ?_
  rw [restrictVec_apply G _ _ i j h]
  unfold extB
  by_cases hin : i ∈ B ∧ j ∈ B
  · rw [dif_pos ((blockGraph G B).mem_edgeSet.2 (blockGraph_adj.2 ⟨h, hin⟩)), if_pos hin]; rfl
  · rw [dif_neg (fun h' => hin (blockGraph_adj.1 ((blockGraph G B).mem_edgeSet.1 h')).2),
      if_neg hin]

/-- **Theorem 6.1, sufficiency.** -/
theorem system61_sufficient (G : SimpleGraph V) [DecidableRel G.Adj] (l : List (Finset V))
    (hl : TreeLike l) (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B)
    (hcls : ∀ B ∈ l, IsTriSet G B ∨ TriFree G B) {x : G.edgeSet → ℝ} (hx : System61 G l x) :
    x ∈ powerHull G 2 := by
  classical
  obtain ⟨p, lam, W, hp0, hF, hT, hV, hX⟩ := hx
  let z : Fin l.length → StateSpace G := fun k =>
    (restrictVec G (blk l k) x, fun v => degIn G (blk l k) p v + triLam G l lam v k)
  have hz1 : ∑ k, (z k).1 = x := by
    refine edge_funext fun i j h => ?_
    rw [Finset.sum_apply]
    obtain ⟨k, hi, hj, hk⟩ := sum_unique_blk hl hcov h
      (fun k => (z k).1 ⟨s(i, j), G.mem_edgeSet.2 h⟩)
      (fun k hk => by simp only [z]; rw [restrictVec_apply G _ _ i j h, if_neg hk])
    rw [hk]
    simp only [z]
    rw [restrictVec_apply G _ _ i j h, if_pos ⟨hi, hj⟩]
  have hz2 : ∀ v, ∑ k, (z k).2 v ≤ 1 := by
    intro v
    simp only [z, Finset.sum_add_distrib]
    rw [← deg_eq_sum_degIn hl hcov]
    exact hV v
  have hzk : ∀ k : Fin l.length, z k ∈ convexHull ℝ (states G (blk l k)) := by
    intro k
    rcases hcls _ (blk_mem k.2) with htri | hfree
    · -- a triangle member
      obtain ⟨hlam0, hdiag, hsym, hpsd, hmass⟩ := hT k htri
      have htri' := htri
      obtain ⟨a, b, c, hab, hac, hbc, hB⟩ := htri
      have hab' := G.ne_of_adj hab
      have hac' := G.ne_of_adj hac
      have hbc' := G.ne_of_adj hbc
      rw [hB] at hdiag hsym hpsd hmass
      rw [edgeMass_tri hab hac hbc] at hmass
      set lm := lam k with hlmdef
      set R := restrictVec G {a, b, c} (x - p) with hR
      have hRv : ∀ u w (huw : G.Adj u w), u ∈ ({a, b, c} : Finset V) →
          w ∈ ({a, b, c} : Finset V) → R (eIdx G huw) = (lm + W k u w) / 2 := by
        intro u w huw hu hw
        rw [hR]
        show restrictVec G {a, b, c} (x - p) ⟨s(u, w), G.mem_edgeSet.2 huw⟩ = _
        rw [restrictVec_apply G _ _ u w huw, if_pos ⟨hu, hw⟩, Pi.sub_apply]
        have := x_eq_triW hl hcov hX (k := k) huw (hB ▸ hu) (hB ▸ hw)
        unfold triW at this
        rw [if_pos ⟨htri', hB ▸ hu, hB ▸ hw⟩] at this
        show x (eIdx G huw) - p (eIdx G huw) = _
        rw [this]; ring
      have hRout : ∀ u w (huw : G.Adj u w),
          ¬ (u ∈ ({a, b, c} : Finset V) ∧ w ∈ ({a, b, c} : Finset V)) → R (eIdx G huw) = 0 := by
        intro u w huw hn
        rw [hR]
        show restrictVec G {a, b, c} (x - p) ⟨s(u, w), G.mem_edgeSet.2 huw⟩ = _
        rw [restrictVec_apply G _ _ u w huw, if_neg hn]
      have hxR : restrictVec G {a, b, c} x = restrictVec G {a, b, c} p + R := by
        funext e
        simp only [hR, restrictVec, Pi.add_apply, Pi.sub_apply]
        split_ifs <;> ring
      have hlmR : lm • (lm⁻¹ • R) = R := by
        by_cases hlm0 : lm = 0
        · have hd0 : ∀ i ∈ ({a, b, c} : Finset V), W k i i = 0 := fun i hi => by
            rw [hdiag i hi, hlm0]
          obtain ⟨w1, w2, w3⟩ := tri_off_zero (W k) hab' hac' hbc' hd0 hsym hpsd
          have hR0 : R = 0 := by
            refine edge_funext fun i j h => ?_
            show R (eIdx G h) = 0
            by_cases hin : i ∈ ({a, b, c} : Finset V) ∧ j ∈ ({a, b, c} : Finset V)
            · rcases tri_edge_cases hab hac hbc h hin.1 hin.2 with he | he | he <;> rw [he]
              · rw [hRv a b hab (by simp) (by simp), hlm0, w1]; norm_num
              · rw [hRv a c hac (by simp) (by simp), hlm0, w2]; norm_num
              · rw [hRv b c hbc (by simp) (by simp), hlm0, w3]; norm_num
            · exact hRout i j h hin
          rw [hR0, smul_zero, smul_zero]
        · rw [smul_smul, mul_inv_cancel₀ hlm0, one_smul]
      have htl : ∀ v, triLam G l lam v k = lm * ind {a, b, c} v := by
        intro v
        unfold triLam ind
        by_cases hv : v ∈ ({a, b, c} : Finset V)
        · rw [if_pos ⟨htri', hB ▸ hv⟩, if_pos hv, mul_one]
        · rw [if_neg (fun h => hv (hB ▸ h.2)), if_neg hv, mul_zero]
      set w : Fin 5 → ℝ := ![p (eIdx G hab), p (eIdx G hac), p (eIdx G hbc), lm,
        1 - lm - (p (eIdx G hab) + p (eIdx G hac) + p (eIdx G hbc))]
      set sv : Fin 5 → StateSpace G := ![(edgeInd G hab, ind {a, b}), (edgeInd G hac, ind {a, c}),
        (edgeInd G hbc, ind {b, c}), (lm⁻¹ • R, ind {a, b, c}), 0]
      have heq : z k = ∑ t, w t • sv t := by
        rw [Fin.sum_univ_five]
        simp only [w, sv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.vecHead,
          Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
          smul_zero, add_zero]
        refine Prod.ext ?_ (funext fun v => ?_)
        · show restrictVec G (blk l k) x = _
          rw [hB, hxR, restrict_tri hab hac hbc]
          simp only [Prod.fst_add, Prod.smul_fst]
          rw [hlmR]
        · show degIn G (blk l k) p v + triLam G l lam v k = _
          rw [hB, degIn_tri hab hac hbc, htl]
          simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      rw [heq, hB]
      refine convex_sum_mem_of_ne (convex_convexHull ℝ _) (fun t => ?_) ?_ (fun t ht => ?_)
      · fin_cases t <;> simp [w] <;> first | exact hp0 _ | exact hlam0 | linarith
      · rw [Fin.sum_univ_five]; simp [w]; ring
      · refine subset_convexHull ℝ _ ?_
        fin_cases t
        · exact edge_state hab (by simp) (by simp)
        · exact edge_state hac (by simp) (by simp)
        · exact edge_state hbc (by simp) (by simp)
        · have hpos : 0 < lm := lt_of_le_of_ne hlam0 (fun h => ht (by simp [w, ← h]))
          refine full_state hab hac hbc hpos hdiag hsym hpsd (fun u w' huw hn => ?_) ?_ ?_ ?_
          · show lm⁻¹ * R (eIdx G huw) = 0
            rw [hRout u w' huw hn, mul_zero]
          · show lm⁻¹ * R (eIdx G hab) = _
            rw [hRv a b hab (by simp) (by simp)]; field_simp
          · show lm⁻¹ * R (eIdx G hac) = _
            rw [hRv a c hac (by simp) (by simp)]; field_simp
          · show lm⁻¹ * R (eIdx G hbc) = _
            rw [hRv b c hbc (by simp) (by simp)]; field_simp
        · exact zero_state G _
    · -- a triangle-free member
      have hnt : ¬ IsTriSet G (blk l k) := fun h => not_triFree_of_isTriSet h hfree
      have hxp : restrictVec G (blk l k) x = restrictVec G (blk l k) p := by
        refine edge_funext fun i j h => ?_
        rw [restrictVec_apply G _ _ i j h, restrictVec_apply G _ _ i j h]
        split_ifs with hin
        · have := x_eq_triW hl hcov hX (k := k) h hin.1 hin.2
          unfold triW at this
          rw [if_neg (fun h' => hnt h'.1), add_zero] at this
          exact this
        · rfl
      have hzk : z k = phiB G (blk l k) (toBlock G (blk l k) p) := by
        refine Prod.ext ?_ (funext fun v => ?_)
        · show restrictVec G (blk l k) x = extB G (blk l k) (toBlock G (blk l k) p)
          rw [hxp, extB_toBlock]
        · show degIn G (blk l k) p v + triLam G l lam v k = occB G (blk l k) _ v
          rw [degIn_eq_occB]
          unfold triLam
          rw [if_neg (fun h => hnt h.1), add_zero]
      rw [hzk]
      have h1 := Set.mem_image_of_mem (phiB G (blk l k)) (hF k hfree)
      rw [LinearMap.image_convexHull] at h1
      refine convexHull_mono ?_ h1
      rintro _ ⟨q, ⟨M, hM, rfl⟩, rfl⟩
      exact matching_state G _ hM
  have hc := tree_coupling G l hl z hzk hz2
  rw [block_assignment_identity G le_rfl l hl hcov]
  have hxz : x = LinearMap.fst ℝ (G.edgeSet → ℝ) (V → ℝ) (∑ k, z k) := by
    rw [map_sum]; exact hz1.symm
  rw [hxz]
  have h2 := Set.mem_image_of_mem (LinearMap.fst ℝ (G.edgeSet → ℝ) (V → ℝ)) hc
  rw [LinearMap.image_convexHull] at h2
  exact convexHull_mono (fst_joint_subset G l) h2

/-! ## Necessity: the solution set is convex -/

theorem toBlock_comb (G : SimpleGraph V) (B : Finset V) (a b : ℝ) (p₁ p₂ : G.edgeSet → ℝ) :
    toBlock G B (a • p₁ + b • p₂) = a • toBlock G B p₁ + b • toBlock G B p₂ := rfl

theorem deg_comb (G : SimpleGraph V) [DecidableRel G.Adj] (a b : ℝ) (p₁ p₂ : G.edgeSet → ℝ)
    (v : V) : deg G (a • p₁ + b • p₂) v = a * deg G p₁ v + b * deg G p₂ v := by
  unfold deg
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

theorem degIn_comb (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (a b : ℝ)
    (p₁ p₂ : G.edgeSet → ℝ) (v : V) :
    degIn G B (a • p₁ + b • p₂) v = a * degIn G B p₁ v + b * degIn G B p₂ v := by
  unfold degIn
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

theorem edgeMass_comb (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (a b : ℝ)
    (p₁ p₂ : G.edgeSet → ℝ) :
    edgeMass G B (a • p₁ + b • p₂) = a * edgeMass G B p₁ + b * edgeMass G B p₂ := by
  unfold edgeMass
  simp only [degIn_comb, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem triLam_comb (G : SimpleGraph V) (l : List (Finset V)) (a b : ℝ)
    (lam₁ lam₂ : Fin l.length → ℝ) (v : V) (k : Fin l.length) :
    triLam G l (a • lam₁ + b • lam₂) v k = a * triLam G l lam₁ v k + b * triLam G l lam₂ v k := by
  unfold triLam
  split_ifs <;> simp

theorem triW_comb (G : SimpleGraph V) (l : List (Finset V)) (a b : ℝ)
    (lam₁ lam₂ : Fin l.length → ℝ) (W₁ W₂ : Fin l.length → Matrix V V ℝ) (i j : V)
    (k : Fin l.length) :
    triW G l (a • lam₁ + b • lam₂) (a • W₁ + b • W₂) i j k =
      a * triW G l lam₁ W₁ i j k + b * triW G l lam₂ W₂ i j k := by
  unfold triW
  split_ifs
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
    ring
  · simp

/-- The solution set of (6.1) is convex. -/
theorem system61_convex (G : SimpleGraph V) [DecidableRel G.Adj] (l : List (Finset V)) :
    Convex ℝ {x | System61 G l x} := by
  rintro x₁ ⟨p₁, l₁, W₁, h0₁, hF₁, hT₁, hV₁, hX₁⟩ x₂ ⟨p₂, l₂, W₂, h0₂, hF₂, hT₂, hV₂, hX₂⟩
    a b ha hb hab
  refine ⟨a • p₁ + b • p₂, a • l₁ + b • l₂, a • W₁ + b • W₂, fun e => ?_, fun k hk => ?_,
    fun k hk => ?_, fun v => ?_, fun i j h => ?_⟩
  · have := h0₁ e; have := h0₂ e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  · rw [toBlock_comb]
    exact convex_convexHull ℝ _ (hF₁ k hk) (hF₂ k hk) ha hb hab
  · obtain ⟨n₁, d₁, s₁, q₁, m₁⟩ := hT₁ k hk
    obtain ⟨n₂, d₂, s₂, q₂, m₂⟩ := hT₂ k hk
    refine ⟨?_, fun i hi => ?_, fun i hi j hj => ?_, fun y => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply,
        d₁ i hi, d₂ i hi]
    · simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        s₁ i hi j hj, s₂ i hi j hj]
    · have e : ∑ i ∈ blk l k, ∑ j ∈ blk l k, y i * (a • W₁ + b • W₂) k i j * y j =
          a * ∑ i ∈ blk l k, ∑ j ∈ blk l k, y i * W₁ k i j * y j +
            b * ∑ i ∈ blk l k, ∑ j ∈ blk l k, y i * W₂ k i j * y j := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [e]
      exact add_nonneg (mul_nonneg ha (q₁ y)) (mul_nonneg hb (q₂ y))
    · rw [edgeMass_comb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left m₁ ha, mul_le_mul_of_nonneg_left m₂ hb]
  · rw [deg_comb]
    simp only [triLam_comb, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left (hV₁ v) ha, mul_le_mul_of_nonneg_left (hV₂ v) hb]
  · show a * x₁ (eIdx G h) + b * x₂ (eIdx G h) = _
    rw [hX₁ i j h, hX₂ i j h]
    simp only [triW_comb, Finset.sum_add_distrib, ← Finset.mul_sum, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

/-! ## Necessity: block assignments solve the system -/

theorem localImage_nonneg {G : SimpleGraph V} {S : Finset V} {y : G.edgeSet → ℝ}
    (hy : y ∈ localImage G 2 S) (e : G.edgeSet) : 0 ≤ y e := by
  obtain ⟨A, -, -, hyA⟩ := hy
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ i j =>
    rw [hyA i j (G.mem_edgeSet.1 he)]
    exact Real.rpow_nonneg (abs_nonneg _) _

theorem localImage_zero {G : SimpleGraph V} {S : Finset V} {y : G.edgeSet → ℝ}
    (hy : y ∈ localImage G 2 S) {i j : V} (h : G.Adj i j) (hn : ¬ (i ∈ S ∧ j ∈ S)) :
    y (eIdx G h) = 0 := by
  obtain ⟨A, -, hsupp, hyA⟩ := hy
  have hA : A i j = 0 := by by_contra hne; exact hn (hsupp i j hne)
  show y ⟨s(i, j), G.mem_edgeSet.2 h⟩ = 0
  rw [hyA i j h, hA, abs_zero, Real.zero_rpow (by norm_num)]

theorem sum_eq_at {G : SimpleGraph V} {l : List (Finset V)} (hl : TreeLike l)
    (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B) {i j : V} (h : G.Adj i j)
    {k₀ : Fin l.length} (hi : i ∈ blk l k₀) (hj : j ∈ blk l k₀) (f : Fin l.length → ℝ)
    (hf : ∀ k : Fin l.length, ¬ (i ∈ blk l k ∧ j ∈ blk l k) → f k = 0) : ∑ k, f k = f k₀ := by
  obtain ⟨k', -, -, hu⟩ := unique_blk hl hcov h
  refine Finset.sum_eq_single k₀ (fun k _ hk => hf k fun ⟨h1, h2⟩ => hk ?_) (by simp)
  rw [hu k h1 h2, hu k₀ hi hj]

/-- A triangle member carrying a full triangle state: the lift of Proposition 2.2. -/
theorem tri_lift {G : SimpleGraph V} {B : Finset V} (hB : IsTriSet G B) {y : G.edgeSet → ℝ}
    (hy : y ∈ localImage G 2 B) :
    ∃ (lm : ℝ) (W : Matrix V V ℝ), 0 ≤ lm ∧ lm ≤ 1 ∧ (∀ i ∈ B, W i i = lm) ∧
      (∀ i ∈ B, ∀ j ∈ B, W i j = W j i) ∧
      (∀ z : V → ℝ, 0 ≤ ∑ i ∈ B, ∑ j ∈ B, z i * W i j * z j) ∧
      ∀ i j (h : G.Adj i j), i ∈ B → j ∈ B → y (eIdx G h) = (lm + W i j) / 2 := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hB
  have hab' := G.ne_of_adj hab
  have hac' := G.ne_of_adj hac
  have hbc' := G.ne_of_adj hbc
  obtain ⟨-, hsq⟩ := (mem_localImage_triangle_iff hab hac hbc y).1 hy
  obtain ⟨lm, h0, h1, hq⟩ := mem_sqTri_iff_lift.1 hsq
  let W : Matrix V V ℝ := fun i j =>
    if i = j then lm else if h : G.Adj i j then 2 * y (eIdx G h) - lm else 0
  have hd : ∀ i ∈ ({a, b, c} : Finset V), W i i = lm := fun i _ => by simp [W]
  have hs : ∀ i ∈ ({a, b, c} : Finset V), ∀ j ∈ ({a, b, c} : Finset V), W i j = W j i := by
    intro i _ j _
    simp only [W]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [if_neg hij, if_neg (Ne.symm hij)]
      by_cases h : G.Adj i j
      · rw [dif_pos h, dif_pos h.symm, eIdx_symm G h]
      · rw [dif_neg h, dif_neg (fun h' => h h'.symm)]
  have hW : ∀ i j (h : G.Adj i j), W i j = 2 * y (eIdx G h) - lm := fun i j h => by
    simp only [W, if_neg (G.ne_of_adj h), dif_pos h]
  refine ⟨lm, W, h0, h1, hd, hs, fun z => ?_, fun i j h _ _ => ?_⟩
  · rw [quad_tri W hab' hac' hbc' hd hs z, hW a b hab, hW a c hac, hW b c hbc]
    have : 0 ≤ liftQ lm (y (eIdx G hab)) (y (eIdx G hac)) (y (eIdx G hbc)) (z a) (z b) (z c) :=
      hq (z a) (z b) (z c)
    unfold liftQ at this
    linarith
  · rw [hW i j h]; ring

/-- Indicators of pairwise disjoint sets sum to at most one. -/
theorem sum_ind_le_one {ι : Type*} [Fintype ι] {S : ι → Finset V}
    (hdisj : ∀ k k', k ≠ k' → Disjoint (S k) (S k')) (v : V) : ∑ k, ind (S k) v ≤ 1 := by
  classical
  by_cases h : ∃ k, v ∈ S k
  · obtain ⟨k, hk⟩ := h
    rw [Finset.sum_eq_single k (fun k' _ hne => by
      simp only [ind]
      rw [if_neg (fun h' => Finset.disjoint_left.1 (hdisj k' k hne) h' hk)]) (by simp)]
    simp [ind, hk]
  · push Not at h
    rw [Finset.sum_eq_zero (fun k _ => by simp [ind, h k])]
    norm_num

/-- `degIn` of a vector supported on `S ⊆ B` only sees `S`. -/
theorem degIn_supp {G : SimpleGraph V} [DecidableRel G.Adj] {S B : Finset V} (hSB : S ⊆ B)
    {y : G.edgeSet → ℝ} (hy : y ∈ localImage G 2 S) (v : V) :
    degIn G B y v = degIn G S y v := by
  unfold degIn
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : G.Adj v w
  · rw [dif_pos h, dif_pos h]
    by_cases hS : v ∈ S ∧ w ∈ S
    · rw [if_pos ⟨hSB hS.1, hSB hS.2⟩, if_pos hS]
    · rw [if_neg hS, localImage_zero hy h hS]
      split_ifs <;> rfl
  · rw [dif_neg h, dif_neg h]

theorem degIn_out {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {y : G.edgeSet → ℝ}
    {v : V} (hv : v ∉ S) : degIn G S y v = 0 := by
  unfold degIn
  refine Finset.sum_eq_zero fun w _ => ?_
  split_ifs with h1 h2
  · exact absurd h2.1 hv
  · rfl
  · rfl

/-- Sets with at most two vertices are triangle-free. -/
theorem triFree_of_card_le_two {G : SimpleGraph V} {S : Finset V} (h : S.card ≤ 2) :
    TriFree G S := by
  intro a ha b hb c hc hab hbc hca
  have h3 : ({a, b, c} : Finset V) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card h3
  rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hab, G.ne_of_adj hca.symm]),
    Finset.card_pair (G.ne_of_adj hbc)] at this
  omega

/-- **Block assignments solve the system (6.1).** -/
theorem assignment_system61 (G : SimpleGraph V) [DecidableRel G.Adj] (l : List (Finset V))
    (hl : TreeLike l) (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B)
    (hcls : ∀ B ∈ l, IsTriSet G B ∨ TriFree G B) {x : G.edgeSet → ℝ}
    (hx : x ∈ assignmentImage G 2 l) : System61 G l x := by
  classical
  obtain ⟨S, hSB, hdisj, y, hy, rfl⟩ := hx
  let full : Fin l.length → Prop := fun k => IsTriSet G (blk l k) ∧ S k = blk l k
  have hlift : ∀ k : Fin l.length, ∃ (lm : ℝ) (W : Matrix V V ℝ), full k →
      0 ≤ lm ∧ lm ≤ 1 ∧ (∀ i ∈ blk l k, W i i = lm) ∧
      (∀ i ∈ blk l k, ∀ j ∈ blk l k, W i j = W j i) ∧
      (∀ z : V → ℝ, 0 ≤ ∑ i ∈ blk l k, ∑ j ∈ blk l k, z i * W i j * z j) ∧
      ∀ i j (h : G.Adj i j), i ∈ blk l k → j ∈ blk l k → y k (eIdx G h) = (lm + W i j) / 2 := by
    intro k
    by_cases hf : full k
    · have hyk := hy k
      rw [hf.2] at hyk
      obtain ⟨lm, W, h⟩ := tri_lift hf.1 hyk
      exact ⟨lm, W, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hf⟩
  choose lmF WF hLW using hlift
  let pk : Fin l.length → G.edgeSet → ℝ := fun k => if full k then 0 else y k
  let lam : Fin l.length → ℝ := fun k => if full k then lmF k else 0
  let W : Fin l.length → Matrix V V ℝ := fun k => if full k then WF k else 0
  have hpk0 : ∀ (k : Fin l.length) e, 0 ≤ pk k e := by
    intro k e; simp only [pk]; split_ifs
    · exact le_rfl
    · exact localImage_nonneg (hy k) e
  have hpkS : ∀ (k : Fin l.length) {i j : V} (h : G.Adj i j), ¬ (i ∈ S k ∧ j ∈ S k) →
      pk k (eIdx G h) = 0 := by
    intro k i j h hn; simp only [pk]; split_ifs
    · rfl
    · exact localImage_zero (hy k) h hn
  have hpkB : ∀ (k : Fin l.length) {i j : V} (h : G.Adj i j), ¬ (i ∈ blk l k ∧ j ∈ blk l k) →
      pk k (eIdx G h) = 0 := fun k i j h hn =>
    hpkS k h fun ⟨h1, h2⟩ => hn ⟨hSB k h1, hSB k h2⟩
  have hykB : ∀ (k : Fin l.length) {i j : V} (h : G.Adj i j), ¬ (i ∈ blk l k ∧ j ∈ blk l k) →
      y k (eIdx G h) = 0 := fun k i j h hn =>
    localImage_zero (hy k) h fun ⟨h1, h2⟩ => hn ⟨hSB k h1, hSB k h2⟩
  -- the value of `p` on the edges of a member
  have hpval : ∀ (k : Fin l.length) {i j : V} (h : G.Adj i j), i ∈ blk l k → j ∈ blk l k →
      (∑ k', pk k') (eIdx G h) = pk k (eIdx G h) := by
    intro k i j h hi hj
    rw [Finset.sum_apply]
    exact sum_eq_at hl hcov h hi hj _ fun k' hn => hpkB k' h hn
  have hdegp : ∀ (k : Fin l.length) v,
      degIn G (blk l k) (∑ k', pk k') v = degIn G (blk l k) (pk k) v := by
    intro k v
    unfold degIn
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with h1 h2
    · exact hpval k h1 h2.1 h2.2
    · rfl
    · rfl
  have hdegpk : ∀ (k : Fin l.length) v, degIn G (blk l k) (pk k) v =
      if full k then 0 else degIn G (S k) (y k) v := by
    intro k v
    simp only [pk]
    split_ifs
    · unfold degIn; simp
    · exact degIn_supp (hSB k) (hy k) v
  -- triangle-freeness of the selected sets of non-full members
  have hSfree : ∀ (k : Fin l.length), ¬ full k → TriFree G (S k) := by
    intro k hf
    rcases hcls _ (blk_mem k.2) with ht | ht
    · apply triFree_of_card_le_two
      obtain ⟨a, b, c, hab, hac, hbc, hB⟩ := ht
      have hss : S k ⊂ blk l k := Finset.ssubset_iff_subset_ne.2 ⟨hSB k, fun h => hf ⟨⟨a, b, c,
        hab, hac, hbc, hB⟩, h⟩⟩
      have := Finset.card_lt_card hss
      have h3 : (blk l k).card ≤ 3 := by rw [hB]; exact Finset.card_le_three
      omega
    · intro a ha b hb c hc
      exact ht a (hSB k ha) b (hSB k hb) c (hSB k hc)
  refine ⟨∑ k, pk k, lam, W, fun e => ?_, fun k hk => ?_, fun k hk => ?_, fun v => ?_,
    fun i j h => ?_⟩
  · rw [Finset.sum_apply]; exact Finset.sum_nonneg fun k _ => hpk0 k e
  · -- triangle-free members: Paper II
    have hnf : ¬ full k := fun h => not_triFree_of_isTriSet h.1 hk
    have he : toBlock G (blk l k) (∑ k', pk k') = toBlock G (blk l k) (y k) := by
      refine edge_funext (G := blockGraph G (blk l k)) fun i j h => ?_
      have hG := (blockGraph_adj.1 h)
      show (∑ k', pk k') (eIdx G hG.1) = y k (eIdx G hG.1)
      rw [hpval k hG.1 hG.2.1 hG.2.2]
      simp only [pk, if_neg hnf]
    rw [he]
    exact powerImage_two_subset_matching _ (noTriangle_blockGraph hk)
      (toBlock_mem_powerImage (hSB k) (hy k))
  · -- triangle members
    by_cases hf : full k
    · obtain ⟨h0, h1, hd, hs, hq, -⟩ := hLW k hf
      have hmass : edgeMass G (blk l k) (∑ k', pk k') = 0 := by
        unfold edgeMass
        rw [Finset.sum_eq_zero fun v _ => by rw [hdegp, hdegpk, if_pos hf]]
        simp
      simp only [lam, W, if_pos hf]
      exact ⟨h0, hd, hs, hq, by rw [hmass]; linarith⟩
    · simp only [lam, W, if_neg hf]
      refine ⟨le_rfl, fun i _ => rfl, fun i _ j _ => rfl, fun z => by simp, ?_⟩
      have hS2 : (S k).card ≤ 2 := by
        obtain ⟨a, b, c, hab, hac, hbc, hB⟩ := hk
        have hss : S k ⊂ blk l k := Finset.ssubset_iff_subset_ne.2 ⟨hSB k, fun h => hf ⟨⟨a, b,
          c, hab, hac, hbc, hB⟩, h⟩⟩
        have := Finset.card_lt_card hss
        have h3 : (blk l k).card ≤ 3 := by rw [hB]; exact Finset.card_le_three
        omega
      have hle : ∀ v, degIn G (blk l k) (∑ k', pk k') v ≤ ind (S k) v := by
        intro v
        rw [hdegp, hdegpk, if_neg hf]
        by_cases hv : v ∈ S k
        · simp only [ind, if_pos hv]
          exact degIn_le_one (hSfree k hf) (hy k) v
        · simp only [ind, if_neg hv, degIn_out hv, le_refl]
      unfold edgeMass
      have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hle v
      rw [sum_ind] at this
      have h2 : ((S k).card : ℝ) ≤ 2 := by exact_mod_cast hS2
      linarith
  · -- vertex inequalities
    rw [deg_eq_sum_degIn hl hcov, ← Finset.sum_add_distrib]
    have hle : ∀ k : Fin l.length,
        degIn G (blk l k) (∑ k', pk k') v + triLam G l lam v k ≤ ind (S k) v := by
      intro k
      rw [hdegp, hdegpk]
      unfold triLam
      by_cases hf : full k
      · obtain ⟨h0, h1, -⟩ := hLW k hf
        simp only [if_pos hf, lam, ind, hf.2]
        split_ifs <;> simp_all
      · simp only [if_neg hf, lam]
        have hz : (if IsTriSet G (blk l k) ∧ v ∈ blk l k then (0 : ℝ) else 0) = 0 := by
          split_ifs <;> rfl
        rw [hz, add_zero]
        by_cases hv : v ∈ S k
        · simp only [ind, if_pos hv]
          exact degIn_le_one (hSfree k hf) (hy k) v
        · simp only [ind, if_neg hv, degIn_out hv, le_refl]
    exact (Finset.sum_le_sum fun k _ => hle k).trans (sum_ind_le_one hdisj v)
  · -- the edge coordinates
    obtain ⟨k₀, hi, hj, -⟩ := unique_blk hl hcov h
    show (∑ k, y k) (eIdx G h) = (∑ k', pk k') (eIdx G h) + ∑ k, triW G l lam W i j k
    rw [Finset.sum_apply, sum_eq_at hl hcov h hi hj _ fun k hn => hykB k h hn,
      hpval k₀ h hi hj, sum_eq_at hl hcov h hi hj _ fun k hn => by
        unfold triW; rw [if_neg (fun h' => hn ⟨h'.2.1, h'.2.2⟩)]]
    unfold triW
    by_cases hf : full k₀
    · obtain ⟨-, -, -, -, -, hval⟩ := hLW k₀ hf
      simp only [pk, lam, W, if_pos hf, if_pos (show IsTriSet G (blk l k₀) ∧ i ∈ blk l k₀ ∧
        j ∈ blk l k₀ from ⟨hf.1, hi, hj⟩), zero_add]
      rw [Pi.zero_apply, zero_add]; exact hval i j h hi hj
    · simp only [pk, lam, W, if_neg hf]
      split_ifs <;> simp

/-! ## Theorem 6.1 -/

/-- **Theorem 6.1.** For a tree-like cover of the edges by triangle-free sets and triangles,
`H₂(G)` is exactly the set of `x` for which the system (6.1) is solvable. -/
theorem theorem_6_1 (G : SimpleGraph V) [DecidableRel G.Adj] (l : List (Finset V))
    (hl : TreeLike l) (hcov : ∀ i j, G.Adj i j → ∃ B ∈ l, i ∈ B ∧ j ∈ B)
    (hcls : ∀ B ∈ l, IsTriSet G B ∨ TriFree G B) :
    powerHull G 2 = {x | System61 G l x} := by
  ext x
  refine ⟨fun hx => ?_, fun hx => system61_sufficient G l hl hcov hcls hx⟩
  rw [block_assignment_identity G le_rfl l hl hcov] at hx
  exact convexHull_min (fun y hy => assignment_system61 G l hl hcov hcls hy)
    (system61_convex G l) hx

/-- **Theorem 6.1 for the blocks of `G`.** If every nonseparable vertex set is triangle-free or a
triangle (equivalently, every block is), then on the block list `l` of
`PSDPowered.exists_blocks`, `H₂(G)` is the projection of the system (6.1). -/
theorem theorem_6_1_blocks (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ B : Finset V, Nonsep G B → IsTriSet G B ∨ TriFree G B) :
    ∃ l : List (Finset V), TreeLike l ∧ (∀ B ∈ l, Nonsep G B) ∧
      (∀ S : Finset V, Nonsep G S → 2 ≤ S.card → ∃ B ∈ l, S ⊆ B) ∧
      powerHull G 2 = {x | System61 G l x} := by
  obtain ⟨l, ht, hns, he, -, hmax⟩ := exists_blocks G
  exact ⟨l, ht, hns, hmax, theorem_6_1 G l ht he fun B hB => hG B (hns B hB)⟩

end PSDPowered
