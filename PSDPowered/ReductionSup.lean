/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDPowered.Reduction
public import PSDPowered.GramTools
public import PSDPowered.HighExponent

/-!
# Theorem 7.2 in supremum form (Paper III)

The set of feasible corrections of a graph is compact (`PSDPowered.isCompact_feasible`): it is
closed (symmetry, positive semidefiniteness through the quadratic form, support) and its entries
lie in `[-1, 1]`. Hence the optimal value

  `Φ_G(w) = sup { ∑_e w_e A_e² : A feasible }`

is attained. For the reduction graph of `H` (weights one on anchor edges, zero elsewhere) this
gives **Theorem 7.2**:

  `Φ_G(w) = n  ↔  H has a real orthogonal representation in ℝ^k`

(`PSDPowered.reductionValue_eq_card_iff`).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The feasible set as an explicit intersection of closed conditions. -/
theorem setOf_feasible_eq (G : SimpleGraph V) :
    {A : Matrix V V ℝ | Feasible G A} =
      {A | ∀ i j, A i j = A j i} ∩ {A | ∀ y : V → ℝ,
        0 ≤ ∑ i, ∑ j, y i * ((1 : Matrix V V ℝ) + A) i j * y j} ∩
        {A | ∀ i j, ¬ G.Adj i j → A i j = 0} := by
  ext A
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Feasible]
  constructor
  · rintro ⟨hh, hpsd, hs⟩
    exact ⟨⟨fun i j => symm_entry hh i j, (posSemidef_iff_quad.1 hpsd).2⟩, hs⟩
  · rintro ⟨⟨hsym, hq⟩, hs⟩
    have hh : A.IsHermitian := IsHermitian.ext fun i j => by simp [hsym j i]
    refine ⟨hh, posSemidef_iff_quad.2 ⟨?_, hq⟩, hs⟩
    refine IsHermitian.ext fun i j => ?_
    simp only [Matrix.add_apply, one_apply, star_trivial, hsym j i]
    by_cases h : i = j <;> simp [h, eq_comm]
where
  symm_entry {A : Matrix V V ℝ} (hA : A.IsHermitian) (i j : V) : A i j = A j i := by
    have := hA.apply i j
    simpa using this.symm

/-- The feasible corrections form a compact set. -/
theorem isCompact_feasible (G : SimpleGraph V) :
    IsCompact {A : Matrix V V ℝ | Feasible G A} := by
  have hK : IsCompact (Set.univ.pi fun _ : V => Set.univ.pi fun _ : V => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hcl : IsClosed {A : Matrix V V ℝ | Feasible G A} := by
    rw [setOf_feasible_eq]
    have hent : ∀ i j, Continuous fun A : Matrix V V ℝ => A i j := fun i j =>
      (continuous_apply j).comp (continuous_apply i)
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hent i j) (hent j i)
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun y => isClosed_le continuous_const ?_
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      simp only [Matrix.add_apply]
      exact (continuous_const.mul (continuous_const.add (hent i j))).mul continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (hent i j) continuous_const
  refine hK.of_isClosed_subset hcl fun A hA => ?_
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i j
  exact abs_le.1 (abs_entry_le_one hA i j)

/-- The optimal value `Φ` of the reduction instance (weights one on anchor edges). -/
def reductionValue (H : SimpleGraph V) (k : ℕ) : ℝ :=
  sSup (reductionObjective '' {A | Feasible (reductionGraph H k) A})

/-- The optimal value is attained. -/
theorem exists_reductionValue_eq (H : SimpleGraph V) (k : ℕ) :
    ∃ A, Feasible (reductionGraph H k) A ∧ reductionObjective A = reductionValue H k := by
  have hc : Continuous fun A : Matrix (V ⊕ Fin k) (V ⊕ Fin k) ℝ => reductionObjective A := by
    unfold reductionObjective
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => ?_
    exact ((continuous_apply _).comp (continuous_apply _)).pow 2
  have hne : (reductionObjective '' {A | Feasible (reductionGraph H k) A}).Nonempty :=
    ⟨_, 0, feasible_zero _, rfl⟩
  obtain ⟨A, hA, hAv⟩ := ((isCompact_feasible _).image hc).sSup_mem hne
  exact ⟨A, hA, hAv⟩

/-- The optimal value is at most `n`. -/
theorem reductionValue_le (H : SimpleGraph V) (k : ℕ) :
    reductionValue H k ≤ Fintype.card V := by
  obtain ⟨A, hA, hv⟩ := exists_reductionValue_eq H k
  rw [← hv]
  exact reductionObjective_le H k hA

/-- **Theorem 7.2 (orthogonality-dimension reduction), supremum form.** For the reduction graph
`G` of `H` with weights one on the anchor edges and zero elsewhere, `Φ_G(w) = n` if and only if
`H` has a real orthogonal representation in dimension `k`. -/
theorem reductionValue_eq_card_iff (H : SimpleGraph V) (k : ℕ) :
    reductionValue H k = Fintype.card V ↔
      ∃ f : V → Fin k → ℝ, (∀ i, f i ≠ 0) ∧ ∀ i j, H.Adj i j → ∑ a, f i a * f j a = 0 := by
  rw [← reduction_attained_iff]
  constructor
  · intro h
    obtain ⟨A, hA, hv⟩ := exists_reductionValue_eq H k
    exact ⟨A, hA, hv.trans h⟩
  · rintro ⟨A, hA, hv⟩
    refine le_antisymm (reductionValue_le H k) ?_
    rw [← hv]
    refine le_csSup ⟨Fintype.card V, ?_⟩ ⟨A, hA, rfl⟩
    rintro _ ⟨B, hB, rfl⟩
    exact reductionObjective_le H k hB

end PSDPowered
