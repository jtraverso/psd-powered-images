/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.TwoPrism

/-!
# Theorem 7.3 (Paper III): the soundness count of the two-prism gadget

The input of Theorem 7.3 is a multigraph, given here by a finite type `E` of edges with
endpoints `ends e = (u, v)` adjacent in a simple graph `H` on `W`. Every edge gives one copy to
each endpoint: the copies are `E × Fin 2`, the copy `(e, 0)` belongs to `u` and `(e, 1)` to `v`
(`PSDPowered.edgeOwn`), so a vertex has as many copies as its degree with multiplicity,
`|C| = 2m` and `T = 6|C| = 12m`.

* `PSDPowered.gadget_sound`: **soundness.** If every 3-coloring of the vertices leaves at least
  `δ m` monochromatic edges (counted with multiplicity), then every feasible correction of the
  gadget has objective at most `(1 - 5δ/172) T`.
* `PSDPowered.gadget_gap`: with `δ = 172/2925` the relative gap is `η = 1/585`.

Proof as in the paper: a vertex with a copy of loss at most `5/43` takes the unique palette
index of that copy (Appendix A, `PSDPowered.gadget_two_prism`); two adjacent such vertices get
different colors (Bessel, `PSDPowered.gadget_orth_overlap`). The remaining vertices are colored
uniformly at random; here the expectation is the finite average over all colorings
`τ : W → Fin 3` (`PSDPowered.three_mul_card_eq`: an edge meeting a randomly colored vertex is
monochromatic for exactly one third of the colorings). The NP-hardness reduction
(Austrin–O'Donnell–Tan–Wright) is not formalized.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PSDPowered

/-! ## Averaging over colorings -/

/-- If `f τ` does not depend on `τ u`, then `τ u = f τ` holds for exactly one third of the
maps `τ : W → Fin 3`. -/
theorem three_mul_card_eq {W : Type*} [Fintype W] [DecidableEq W] (u : W)
    (f : (W → Fin 3) → Fin 3) (hf : ∀ τ t, f (Function.update τ u t) = f τ) :
    3 * (Finset.univ.filter fun τ : W → Fin 3 => τ u = f τ).card =
      Fintype.card (W → Fin 3) := by
  set S : Fin 3 → Finset (W → Fin 3) := fun k => Finset.univ.filter fun τ => τ u = f τ + k
    with hS
  have hshift : ∀ k, (S k).card = (S (k + 1)).card := by
    intro k
    refine Finset.card_nbij' (fun τ => Function.update τ u (τ u + 1))
      (fun τ => Function.update τ u (τ u - 1)) ?_ ?_ ?_ ?_
    · intro τ hτ
      have hτ' : τ u = f τ + k := (Finset.mem_filter.1 (Finset.mem_coe.1 hτ)).2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      show Function.update τ u (τ u + 1) u = f (Function.update τ u (τ u + 1)) + (k + 1)
      rw [hf, Function.update_self, hτ', add_assoc]
    · intro τ hτ
      have hτ' : τ u = f τ + (k + 1) := (Finset.mem_filter.1 (Finset.mem_coe.1 hτ)).2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      show Function.update τ u (τ u - 1) u = f (Function.update τ u (τ u - 1)) + k
      rw [hf, Function.update_self, hτ', ← add_assoc, add_sub_cancel_right]
    · intro τ _
      funext w
      by_cases hw : w = u
      · subst hw; simp
      · simp [Function.update_of_ne hw]
    · intro τ _
      funext w
      by_cases hw : w = u
      · subst hw; simp
      · simp [Function.update_of_ne hw]
  have hsum : Fintype.card (W → Fin 3) = ∑ k : Fin 3, (S k).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun τ => τ u - f τ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ => congrArg Finset.card (Finset.filter_congr ?_)
    intro τ _
    exact sub_eq_iff_eq_add'.trans (by rw [add_comm])
  have h0 : S 0 = Finset.univ.filter fun τ : W → Fin 3 => τ u = f τ := by
    simp only [hS, add_zero]
  have e01 := hshift 0
  have e12 := hshift 1
  rw [show (0 : Fin 3) + 1 = 1 from rfl] at e01
  rw [show (1 : Fin 3) + 1 = 2 from rfl] at e12
  rw [hsum, Fin.sum_univ_three, ← h0]
  omega

/-! ## The multigraph gadget -/

variable {W : Type*} [Fintype W] [DecidableEq W] {E : Type*} [Fintype E] [DecidableEq E]

/-- The owners of the copies `E × Fin 2`: `(e, 0)` belongs to the first endpoint of `e` and
`(e, 1)` to the second. -/
def edgeOwn (ends : E → W × W) : E × Fin 2 → W :=
  fun c => if c.2 = 0 then (ends c.1).1 else (ends c.1).2

/-- The number of monochromatic edges (with multiplicity) of a 3-coloring. -/
def monoCount (ends : E → W × W) (κ : W → Fin 3) : ℕ :=
  (Finset.univ.filter fun e => κ (ends e).1 = κ (ends e).2).card

/-- **Theorem 7.3, soundness.** Let every 3-coloring of the multigraph `(W, E, ends)` leave at
least `δ m` monochromatic edges (`m = |E|`). Then every feasible correction of the two-prism
gadget has objective at most `(1 - 5δ/172) T`, `T = 12m = |V(G)| - 3`. -/
theorem gadget_sound (H : SimpleGraph W) (ends : E → W × W)
    (hends : ∀ e, H.Adj (ends e).1 (ends e).2) {δ : ℝ}
    (hδ : ∀ κ : W → Fin 3, δ * Fintype.card E ≤ monoCount ends κ)
    {A : Matrix (GVert (E × Fin 2)) (GVert (E × Fin 2)) ℝ}
    (hA : Feasible (gadgetGraph H (edgeOwn ends)) A) :
    gadgetObjective A ≤ (1 - 5 * δ / 172) * (12 * Fintype.card E) := by
  classical
  set own := edgeOwn ends with hown
  set L : E × Fin 2 → ℝ := fun c => copyLoss A c with hLdef
  have hL0 : ∀ c, 0 ≤ L c := fun c => copyLoss_nonneg hA c
  set good : W → Prop := fun v => ∃ c, own c = v ∧ L c ≤ 5 / 43 with hgood
  have hcol : ∀ v, good v → ∃ j : Fin 3, ∃ c, own c = v ∧
      1 / 2 < A (.inr (c, 1, 0)) (.inl j) ^ 2 := by
    rintro v ⟨c, hc, hcL⟩
    obtain ⟨j, hj, -⟩ := gadget_two_prism hA c hcL
    exact ⟨j, c, hc, hj⟩
  set col : W → Fin 3 := fun v => if h : good v then (hcol v h).choose else 0 with hcoldef
  have hcolspec : ∀ v, good v → ∃ c, own c = v ∧
      1 / 2 < A (.inr (c, 1, 0)) (.inl (col v)) ^ 2 := by
    intro v hv
    simp only [hcoldef, dif_pos hv]
    exact (hcol v hv).choose_spec
  set κ : (W → Fin 3) → W → Fin 3 := fun τ v => if good v then col v else τ v with hκ
  -- two good endpoints of an edge get different colors
  have hgg : ∀ e, good (ends e).1 → good (ends e).2 → ∀ τ,
      κ τ (ends e).1 ≠ κ τ (ends e).2 := by
    intro e hu hv τ heq
    simp only [hκ, if_pos hu, if_pos hv] at heq
    obtain ⟨c, hc, hcj⟩ := hcolspec _ hu
    obtain ⟨c', hc', hc'j⟩ := hcolspec _ hv
    have hcc : c ≠ c' := by
      rintro rfl
      exact (H.ne_of_adj (hends e)) (hc.symm.trans hc')
    have hyy : ((c, 1, 0) : (E × Fin 2) × Fin 2 × Fin 3) ≠ (c', 1, 0) := by
      intro h; exact hcc (congrArg Prod.fst h)
    have hcons : gCons H own (.inr (c, 1, 0)) (.inr (c', 1, 0)) :=
      Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, by rw [hc, hc']; exact hends e⟩)
    have := gadget_orth_overlap hA hyy hcons (col (ends e).1)
    rw [heq] at this hcj
    linarith
  -- an edge meeting a vertex of `bad` is monochromatic for one third of the colorings
  set N := Fintype.card (W → Fin 3) with hN
  have hcount : ∀ e, 3 * (Finset.univ.filter fun τ : W → Fin 3 =>
      κ τ (ends e).1 = κ τ (ends e).2).card =
      if good (ends e).1 ∧ good (ends e).2 then 0 else N := by
    intro e
    have hne : (ends e).1 ≠ (ends e).2 := H.ne_of_adj (hends e)
    split_ifs with hb
    · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun τ _ => hgg e hb.1 hb.2 τ)]
    · by_cases hu : good (ends e).1
      · have hv : ¬ good (ends e).2 := fun hv => hb ⟨hu, hv⟩
        have := three_mul_card_eq (ends e).2 (fun τ => κ τ (ends e).1) (fun τ t => by
          show (if good (ends e).1 then col (ends e).1
              else Function.update τ (ends e).2 t (ends e).1) =
            (if good (ends e).1 then col (ends e).1 else τ (ends e).1)
          rw [Function.update_of_ne hne])
        rw [hN, ← this]
        congr 2
        refine Finset.filter_congr fun τ _ => ?_
        simp only [hκ, if_neg hv]
        exact eq_comm
      · have := three_mul_card_eq (ends e).1 (fun τ => κ τ (ends e).2) (fun τ t => by
          show (if good (ends e).2 then col (ends e).2
              else Function.update τ (ends e).1 t (ends e).2) =
            (if good (ends e).2 then col (ends e).2 else τ (ends e).2)
          rw [Function.update_of_ne hne.symm])
        rw [hN, ← this]
        congr 2
        refine Finset.filter_congr fun τ _ => ?_
        simp only [hκ, if_neg hu]
  set badE : Finset E := Finset.univ.filter fun e => ¬ (good (ends e).1 ∧ good (ends e).2)
    with hbadE
  have hsumτ : 3 * ∑ τ : W → Fin 3, monoCount ends (κ τ) = N * badE.card := by
    have hswap : ∑ τ : W → Fin 3, monoCount ends (κ τ) =
        ∑ e, (Finset.univ.filter fun τ : W → Fin 3 => κ τ (ends e).1 = κ τ (ends e).2).card := by
      simp only [monoCount, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    simp only [hcount]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
      mul_comm]
  -- the averaged hypothesis
  have hNpos : (0 : ℝ) < N := by
    rw [hN]; exact_mod_cast Fintype.card_pos
  have havg : (N : ℝ) * (δ * Fintype.card E) ≤ ∑ τ : W → Fin 3, (monoCount ends (κ τ) : ℝ) := by
    calc (N : ℝ) * (δ * Fintype.card E) = ∑ _τ : W → Fin 3, δ * Fintype.card E := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun τ _ => hδ (κ τ)
  have hsumR : 3 * ∑ τ : W → Fin 3, (monoCount ends (κ τ) : ℝ) = N * badE.card := by
    exact_mod_cast hsumτ
  have hbad3 : 3 * δ * Fintype.card E ≤ badE.card := by
    have : (N : ℝ) * (3 * δ * Fintype.card E) ≤ N * badE.card := by nlinarith
    exact le_of_mul_le_mul_left this hNpos
  -- bad edges inject into copies of bad vertices
  set badC : Finset (E × Fin 2) := Finset.univ.filter fun c => ¬ good (own c) with hbadC
  have hinj : badE.card ≤ badC.card := by
    refine Finset.card_le_card_of_injOn
      (fun e => (e, if good (ends e).1 then 1 else 0)) ?_ ?_
    · intro e he
      simp only [hbadE, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he
      simp only [hbadC, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, hown,
        edgeOwn]
      by_cases hu : good (ends e).1
      · simp only [if_pos hu]
        exact fun hv => he ⟨hu, by simpa using hv⟩
      · simpa [if_neg hu] using hu
    · intro e _ e' _ h
      exact congrArg Prod.fst h
  have hbadL : ∀ c ∈ badC, 5 / 43 ≤ L c := by
    intro c hc
    simp only [hbadC, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    by_contra h
    push_neg at h
    exact hc ⟨c, rfl, h.le⟩
  have hLsum : 5 / 43 * (badC.card : ℝ) ≤ ∑ c, L c := by
    calc 5 / 43 * (badC.card : ℝ) = ∑ _c ∈ badC, (5 / 43 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ c ∈ badC, L c := Finset.sum_le_sum hbadL
      _ ≤ ∑ c, L c := Finset.sum_le_univ_sum_of_nonneg hL0
  have hobj := gadgetObjective_eq_sub A
  have hcardC : (Fintype.card (E × Fin 2) : ℝ) = 2 * Fintype.card E := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rw [hcardC] at hobj
  have hinjR : (badE.card : ℝ) ≤ badC.card := by exact_mod_cast hinj
  simp only [hLdef] at hLsum
  nlinarith

/-- **Theorem 7.3, the explicit gap `η = 1/585`.** If every 3-coloring leaves at least
`(172/2925) m` monochromatic edges, every feasible objective is at most `(1 - 1/585) T`. -/
theorem gadget_gap (H : SimpleGraph W) (ends : E → W × W)
    (hends : ∀ e, H.Adj (ends e).1 (ends e).2)
    (hδ : ∀ κ : W → Fin 3, 172 / 2925 * (Fintype.card E : ℝ) ≤ monoCount ends κ)
    {A : Matrix (GVert (E × Fin 2)) (GVert (E × Fin 2)) ℝ}
    (hA : Feasible (gadgetGraph H (edgeOwn ends)) A) :
    gadgetObjective A ≤ (1 - 1 / 585) * (12 * Fintype.card E) := by
  have := gadget_sound H ends hends hδ hA
  rw [show (1 : ℝ) - 5 * (172 / 2925) / 172 = 1 - 1 / 585 by norm_num] at this
  exact this

end PSDPowered
