-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
import Resource.Stabilise

/-!
  # The right-handed star equation

  Verified: Lean 4.35.0 (pinned via `lean-toolchain`), no Mathlib.

  * `matPowSum_succ_right`: the right-handed Bellman recurrence
    `S_{p+1} = I ⊞ S_p ⊠ A`, in every resource semiring.
  * `matStar_fixpoint_right`: `A* = I ⊞ A* ⊠ A` when the unit absorbs.

  Textbook: the star satisfies both unfolding equations.

  No incomplete-proof tactics, no axiom declarations.
-/

namespace Resource.Closure

open scoped Resource.ResourceSemiring
open scoped Resource.ResourceAlgebra

universe u

variable {R : Type u} [Resource.ResourceAlgebra R]

/-- **Right-handed Bellman recurrence**: `S_{p+1} = I ⊞ S_p ⊠ A`. -/
theorem matPowSum_succ_right {n : Nat} (A : Mat n R) (p : Nat) :
    matPowSum A (p + 1) = matAdd matId (matMul (matPowSum A p) A) := by
  induction p with
  | zero =>
    show matAdd matId matZero = matAdd matId (matMul matZero A)
    rw [zero_matMul]
  | succ p ih =>
    calc matPowSum A (p + 1 + 1)
        = matAdd (matPow A (p + 1)) (matPowSum A (p + 1)) := rfl
      _ = matAdd (matPow A (p + 1)) (matAdd matId (matMul (matPowSum A p) A)) := by
          rw [ih]
      _ = matAdd matId (matAdd (matPow A (p + 1)) (matMul (matPowSum A p) A)) := by
          rw [← matAdd_assoc, matAdd_comm (matPow A (p + 1)) matId, matAdd_assoc]
      _ = matAdd matId (matAdd (matMul (matPow A p) A) (matMul (matPowSum A p) A)) := by
          rw [matPow_succ_right]
      _ = matAdd matId (matMul (matAdd (matPow A p) (matPowSum A p)) A) := by
          rw [matMul_add_right]
      _ = matAdd matId (matMul (matPowSum A (p + 1)) A) := rfl

/-- If the partial sums repeat at `p`, `S_p` also solves the right-handed
    equation `X = I ⊞ X ⊠ A`. -/
theorem matPowSum_fixpoint_right {n : Nat} (A : Mat n R) (p : Nat)
    (h : matPowSum A (p + 1) = matPowSum A p) :
    matPowSum A p = matAdd matId (matMul (matPowSum A p) A) := by
  rw [← matPowSum_succ_right A p, h]

/-- **The right-handed star equation** `A* = I ⊞ A* ⊠ A`, when the unit
    absorbs. -/
theorem matStar_fixpoint_right (hab : UnitAbsorbs R) {n : Nat} (A : Mat n R) :
    matStar A = matAdd matId (matMul (matStar A) A) :=
  matPowSum_fixpoint_right A n (matPowSum_stabilises hab A)

end Resource.Closure
