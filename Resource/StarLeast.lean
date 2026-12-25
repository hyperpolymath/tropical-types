-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
import Resource.StarRight
import Resource.Instances.Linear

/-!
  # Leastness of the Kleene star

  Verified: Lean 4.35.0 (pinned via `lean-toolchain`), no Mathlib.

  The canonical order on matrices is `M ≤ N ⇔ M ⊞ N = N` (`MatLe`), the
  entrywise form of `Resource.canonicalLe`.

  * `fixpoint_unfold` (**no hypothesis**): every solution of `X = I ⊞ A ⊠ X`
    satisfies `X = S_p ⊞ A^p ⊠ X` for all `p`.  So each partial sum, and
    `matStar A`, is below `X` in the *natural* preorder (`∃ C, S ⊞ C = X`) of
    any resource semiring.
  * `matPowSum_le_of_prefixpoint` / `matStar_le_of_prefixpoint` (**idempotent
    `⊞` only**): if `I ⊞ A ⊠ X ≤ X` then `S_p ≤ X` for all `p`, in particular
    `matStar A ≤ X`.  `UnitAbsorbs` is not needed for this half.
  * `matStar_least_fixpoint` (**`UnitAbsorbs`**): `matStar A` is a solution
    and is below every pre-fixed point: it is the least solution.
  * `leastness_fails_without_idempotence`: at the `{0,1,ω}` linear usage
    semiring (not idempotent) a solution `X` exists with `matStar A ⊞ X ≠ X`.
    So idempotence cannot be dropped from the canonical-order statement.

  Textbook (least fixed point of `X ↦ I ⊞ A ⊠ X` in a dioid; Kleene / Conway).

  No incomplete-proof tactics, no axiom declarations.
-/

namespace Resource.Closure

open scoped Resource.ResourceSemiring
open scoped Resource.ResourceAlgebra

universe u

variable {R : Type u} [Resource.ResourceAlgebra R]

/-- The canonical order on matrices: `M ≤ N` iff `M ⊞ N = N`. -/
def MatLe {n : Nat} (M N : Mat n R) : Prop := matAdd M N = N

theorem matLe_entry {n : Nat} {M N : Mat n R} (h : MatLe M N) (i j : Fin n) :
    Resource.canonicalLe (M i j) (N i j) :=
  congrFun (congrFun h i) j

theorem matLe_of_entry {n : Nat} {M N : Mat n R}
    (h : ∀ i j, Resource.canonicalLe (M i j) (N i j)) : MatLe M N := by
  funext i j; exact h i j

theorem matAdd_idem (idem : ∀ a : R, a ⊞ a = a) {n : Nat} (M : Mat n R) :
    matAdd M M = M := by
  funext i j; exact idem _

theorem MatLe.refl (idem : ∀ a : R, a ⊞ a = a) {n : Nat} (M : Mat n R) : MatLe M M :=
  matAdd_idem idem M

theorem MatLe.trans {n : Nat} {P Q X : Mat n R} (hPQ : MatLe P Q) (hQX : MatLe Q X) :
    MatLe P X := by
  show matAdd P X = X
  calc matAdd P X = matAdd P (matAdd Q X) := congrArg (matAdd P) hQX.symm
    _ = matAdd (matAdd P Q) X := (matAdd_assoc P Q X).symm
    _ = matAdd Q X := congrArg (fun M => matAdd M X) hPQ
    _ = X := hQX

theorem MatLe.antisymm {n : Nat} {P Q : Mat n R} (h₁ : MatLe P Q) (h₂ : MatLe Q P) :
    P = Q := by
  have h₁' : matAdd P Q = Q := h₁
  have h₂' : matAdd Q P = P := h₂
  rw [← h₁', matAdd_comm P Q, h₂']

/-- A join is below `X` when both parts are. -/
theorem MatLe.join {n : Nat} {P Q X : Mat n R} (hP : MatLe P X) (hQ : MatLe Q X) :
    MatLe (matAdd P Q) X := by
  show matAdd (matAdd P Q) X = X
  rw [matAdd_assoc]
  calc matAdd P (matAdd Q X) = matAdd P X := congrArg (matAdd P) hQ
    _ = X := hP

/-- With idempotent `⊞`, the left part of a join below `X` is below `X`. -/
theorem MatLe.of_join_left (idem : ∀ a : R, a ⊞ a = a) {n : Nat} {P Q X : Mat n R}
    (h : MatLe (matAdd P Q) X) : MatLe P X := by
  show matAdd P X = X
  calc matAdd P X = matAdd P (matAdd (matAdd P Q) X) := congrArg (matAdd P) h.symm
    _ = matAdd (matAdd P (matAdd P Q)) X := (matAdd_assoc _ _ _).symm
    _ = matAdd (matAdd (matAdd P P) Q) X := by rw [← matAdd_assoc P P Q]
    _ = matAdd (matAdd P Q) X := by rw [matAdd_idem idem]
    _ = X := h

/-- With idempotent `⊞`, the right part of a join below `X` is below `X`. -/
theorem MatLe.of_join_right (idem : ∀ a : R, a ⊞ a = a) {n : Nat} {P Q X : Mat n R}
    (h : MatLe (matAdd P Q) X) : MatLe Q X := by
  have h' : MatLe (matAdd Q P) X := by
    show matAdd (matAdd Q P) X = X
    rw [matAdd_comm Q P]; exact h
  exact MatLe.of_join_left idem h'

/-- Left multiplication is monotone for the canonical order. -/
theorem MatLe.mul_left {n : Nat} {P Q : Mat n R} (h : MatLe P Q) (M : Mat n R) :
    MatLe (matMul M P) (matMul M Q) := by
  show matAdd (matMul M P) (matMul M Q) = matMul M Q
  rw [← matMul_add_left]
  exact congrArg (matMul M) h

/-- Right multiplication is monotone for the canonical order. -/
theorem MatLe.mul_right {n : Nat} {P Q : Mat n R} (h : MatLe P Q) (M : Mat n R) :
    MatLe (matMul P M) (matMul Q M) := by
  show matAdd (matMul P M) (matMul Q M) = matMul Q M
  rw [← matMul_add_right]
  exact congrArg (fun X => matMul X M) h

/-- **Unfolding a solution** (no hypothesis on the semiring): if
    `X = I ⊞ A ⊠ X` then `X = S_p ⊞ A^p ⊠ X` for every `p`. -/
theorem fixpoint_unfold {n : Nat} (A X : Mat n R)
    (hX : X = matAdd matId (matMul A X)) (p : Nat) :
    X = matAdd (matPowSum A p) (matMul (matPow A p) X) := by
  induction p with
  | zero =>
    show X = matAdd matZero (matMul matId X)
    rw [matZero_add, matId_matMul]
  | succ p ih =>
    have h1 : matMul (matPow A p) X
        = matAdd (matPow A p) (matMul (matPow A (p + 1)) X) := by
      calc matMul (matPow A p) X
          = matMul (matPow A p) (matAdd matId (matMul A X)) :=
            congrArg (matMul (matPow A p)) hX
        _ = matAdd (matMul (matPow A p) matId) (matMul (matPow A p) (matMul A X)) :=
            matMul_add_left _ _ _
        _ = matAdd (matPow A p) (matMul (matMul (matPow A p) A) X) := by
            rw [matMul_matId, matMul_assoc]
        _ = matAdd (matPow A p) (matMul (matPow A (p + 1)) X) := by
            rw [← matPow_succ_right]
    calc X = matAdd (matPowSum A p) (matMul (matPow A p) X) := ih
      _ = matAdd (matPowSum A p)
            (matAdd (matPow A p) (matMul (matPow A (p + 1)) X)) :=
          congrArg (matAdd (matPowSum A p)) h1
      _ = matAdd (matAdd (matPow A p) (matPowSum A p))
            (matMul (matPow A (p + 1)) X) := by
          rw [← matAdd_assoc, matAdd_comm (matPowSum A p) (matPow A p)]
      _ = matAdd (matPowSum A (p + 1)) (matMul (matPow A (p + 1)) X) := rfl

/-- **Every partial sum is below every pre-fixed point**, given only that `⊞`
    is idempotent. -/
theorem matPowSum_le_of_prefixpoint (idem : ∀ a : R, a ⊞ a = a) {n : Nat}
    (A X : Mat n R) (hX : MatLe (matAdd matId (matMul A X)) X) (p : Nat) :
    MatLe (matPowSum A p) X := by
  induction p with
  | zero => exact matZero_add X
  | succ p ih =>
    show MatLe (matPowSum A (p + 1)) X
    rw [matPowSum_succ]
    exact MatLe.join (MatLe.of_join_left idem hX)
      (MatLe.trans (MatLe.mul_left ih A) (MatLe.of_join_right idem hX))

/-- **`matStar A` is below every pre-fixed point** of `X ↦ I ⊞ A ⊠ X`, given
    only that `⊞` is idempotent. -/
theorem matStar_le_of_prefixpoint (idem : ∀ a : R, a ⊞ a = a) {n : Nat}
    (A X : Mat n R) (hX : MatLe (matAdd matId (matMul A X)) X) :
    MatLe (matStar A) X :=
  matPowSum_le_of_prefixpoint idem A X hX n

/-- **The star is the least solution** when the unit absorbs: it solves
    `X = I ⊞ A ⊠ X`, and it is below every pre-fixed point. -/
theorem matStar_least_fixpoint (hab : UnitAbsorbs R) {n : Nat} (A : Mat n R) :
    matStar A = matAdd matId (matMul A (matStar A)) ∧
    ∀ X : Mat n R, MatLe (matAdd matId (matMul A X)) X → MatLe (matStar A) X :=
  ⟨matStar_fixpoint_of_unitAbsorbs hab A,
   fun X hX => matStar_le_of_prefixpoint (unitAbsorbs_idem hab) A X hX⟩

end Resource.Closure

namespace Resource.Closure.Witness

open Resource.Closure
open Resource.Instances (Linear)

/-- **Idempotence cannot be dropped.**  At the linear usage semiring
    `{0,1,ω}` (where `1 ⊞ 1 = ω`), the `1 × 1` zero matrix has the solution
    `X = I` of `X = I ⊞ A ⊠ X`, yet `matStar A ⊞ X ≠ X`. -/
theorem leastness_fails_without_idempotence :
    ∃ (A X : Mat 1 Linear), X = matAdd matId (matMul A X) ∧ ¬ MatLe (matStar A) X := by
  refine ⟨matZero, matId, ?_, ?_⟩
  · funext i j
    have hi : i = ⟨0, Nat.succ_pos 0⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, Nat.succ_pos 0⟩ := Fin.ext (by omega)
    rw [hi, hj]; decide
  · intro h
    have := congrFun (congrFun h ⟨0, Nat.succ_pos 0⟩) ⟨0, Nat.succ_pos 0⟩
    revert this
    decide

end Resource.Closure.Witness
