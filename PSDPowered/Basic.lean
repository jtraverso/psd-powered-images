/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Powered images of sparse PSD cones: basic definitions

Paper III (Preprint 1.0, doi:10.5281/zenodo.24989840), §1. For a finite simple graph `G` on
`V`, a *feasible correction* is a real symmetric matrix `A` with `I + A ⪰ 0` and `A i j = 0`
whenever `i` and `j` are not adjacent (in particular `A` has zero diagonal). The powered image
`Q_r(G)` (`PSDPowered.powerImage`) consists of the vectors `(|A_e|^r)_{e ∈ E}`, indexed by
`G.edgeSet`; this is literally the definition `SparsePSDMatching.powerImage` of the Paper II
package. `H_r(G)` is its convex hull.

This file also provides Gram factorizations of PSD matrices and PSD-ness of Gram matrices,
used throughout.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false

namespace PSDPowered

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A feasible correction: `A` symmetric, `I + A` positive semidefinite, and `A` vanishes off
the edges of `G` (including the diagonal). -/
def Feasible (G : SimpleGraph V) (A : Matrix V V ℝ) : Prop :=
  A.IsHermitian ∧ ((1 : Matrix V V ℝ) + A).PosSemidef ∧ ∀ i j, ¬ G.Adj i j → A i j = 0

/-- `Q_r(G)`: absolute `r`-th powers, on the edges, of the feasible corrections. -/
def powerImage (G : SimpleGraph V) (r : ℝ) : Set (G.edgeSet → ℝ) :=
  {x | ∃ A : Matrix V V ℝ, Feasible G A ∧
    ∀ i j (h : G.Adj i j), x ⟨s(i, j), G.mem_edgeSet.2 h⟩ = |A i j| ^ r}

/-- `H_r(G) = conv Q_r(G)`. -/
def powerHull (G : SimpleGraph V) (r : ℝ) : Set (G.edgeSet → ℝ) :=
  convexHull ℝ (powerImage G r)

/-! ## Edge vectors -/

/-- Two edge vectors agree once they agree on every ordered adjacent pair. -/
theorem edge_funext {G : SimpleGraph V} {x y : G.edgeSet → ℝ}
    (h : ∀ i j (hij : G.Adj i j), x ⟨s(i, j), G.mem_edgeSet.2 hij⟩ =
      y ⟨s(i, j), G.mem_edgeSet.2 hij⟩) : x = y := by
  funext e
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ i j => exact h i j (G.mem_edgeSet.1 he)

/-! ## Gram matrices -/

/-- The Gram matrix of a family of vectors. -/
def gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : V → E) :
    Matrix V V ℝ :=
  fun i j => ⟪w i, w j⟫_ℝ

theorem gram_isHermitian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : V → E) : (gram w).IsHermitian :=
  IsHermitian.ext fun i j => by simp [gram, real_inner_comm]

theorem gram_quadratic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : V → E) (x : V → ℝ) :
    star x ⬝ᵥ (gram w *ᵥ x) = ⟪∑ i, x i • w i, ∑ i, x i • w i⟫_ℝ := by
  simp only [dotProduct, mulVec, gram, star_trivial, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Finset.mul_sum, conj_trivial]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Gram matrices are positive semidefinite. -/
theorem gram_posSemidef {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : V → E) : (gram w).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (gram_isHermitian w) fun x => ?_
  rw [gram_quadratic]
  exact real_inner_self_nonneg

/-- Every positive semidefinite real matrix is a Gram matrix (of vectors in `ℝ^V`). -/
theorem exists_gram_of_posSemidef {X : Matrix V V ℝ} (hX : X.PosSemidef) :
    ∃ w : V → EuclideanSpace ℝ V, ∀ i j, X i j = ⟪w i, w j⟫_ℝ := by
  open scoped MatrixOrder in
  set S := CFC.sqrt X with hSdef
  have hSS : S * S = X := CFC.sqrt_mul_sqrt_self X hX.nonneg
  have hSh : S.IsHermitian := (CFC.sqrt_nonneg X).posSemidef.1
  refine ⟨fun i => WithLp.toLp 2 (fun k => S k i), fun i j => ?_⟩
  rw [← hSS, mul_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hSh.apply k i
  simp only [star_trivial] at this
  rw [← this]
  ring

/-- The diagonal of a positive semidefinite matrix is nonnegative. -/
theorem posSemidef_diag_nonneg {X : Matrix V V ℝ} (hX : X.PosSemidef) (i : V) : 0 ≤ X i i := by
  obtain ⟨w, hw⟩ := exists_gram_of_posSemidef hX
  rw [hw]
  exact real_inner_self_nonneg

/-- A sum of a positive semidefinite matrix and a nonnegative diagonal matrix. -/
theorem posSemidef_add_diagonal {X : Matrix V V ℝ} (hX : X.PosSemidef) {d : V → ℝ}
    (hd : ∀ i, 0 ≤ d i) : (X + diagonal d).PosSemidef :=
  hX.add (PosSemidef.diagonal (fun i => hd i))

/-! ## Quadratic forms -/

/-- The real quadratic form of a matrix. -/
theorem quad_eq (M : Matrix V V ℝ) (x : V → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) = ∑ i, ∑ j, x i * M i j * x j := by
  simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem posSemidef_iff_quad {M : Matrix V V ℝ} :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ x : V → ℝ, 0 ≤ ∑ i, ∑ j, x i * M i j * x j := by
  rw [posSemidef_iff_dotProduct_mulVec]
  simp only [quad_eq]

/-- For a feasible correction, the quadratic form of `I + A`. -/
theorem quad_one_add (A : Matrix V V ℝ) (x : V → ℝ) :
    ∑ i, ∑ j, x i * ((1 : Matrix V V ℝ) + A) i j * x j =
      ∑ i, x i ^ 2 + ∑ i, ∑ j, x i * A i j * x j := by
  simp only [Matrix.add_apply, one_apply, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_ite, ite_mul, sq]

end PSDPowered
