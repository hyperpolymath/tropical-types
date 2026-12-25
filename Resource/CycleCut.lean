-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
import Resource.Walks

/-!
  # Cycle-cutting when the unit absorbs

  Verified: Lean 4.35.0 (pinned via `lean-toolchain`), no Mathlib.

  Hypothesis: `UnitAbsorbs R`, i.e. `one ⊞ c = one` for all `c` (no cycle beats
  the empty walk).  This is NOT `Resource.Closure.Absorb` (`a ⊑ a ⊞ b`), which
  says nothing about `one` and does not imply it; it is passed explicitly and
  the interface is unchanged.

  * `absorb_cycle`: under `UnitAbsorbs`, `x ⊠ y ⊞ x ⊠ (c ⊠ y) = x ⊠ y`.
  * `openWeight_append`: the weight of a concatenated walk is the product.
  * `cycle_cut`: if the middle segment `c` of the walk `w₁ ++ c ++ w₂` returns
    to where it started, then under `UnitAbsorbs` the shorter walk `w₁ ++ w₂`
    absorbs it: `openWeight (w₁ ++ w₂) ⊞ openWeight (w₁ ++ c ++ w₂)
    = openWeight (w₁ ++ w₂)`.

  Stated as an equation in `⊞`, so no order hypothesis is needed.  Textbook.

  No incomplete-proof tactics, no axiom declarations.
-/

namespace Resource.Closure

open scoped Resource.ResourceSemiring
open scoped Resource.ResourceAlgebra

universe u

variable {R : Type u} [Resource.ResourceAlgebra R]

/-- The unit absorbs every grade under `⊞`: `one ⊞ c = one`. -/
abbrev UnitAbsorbs (R : Type u) [Resource.ResourceAlgebra R] : Prop :=
  ∀ c : R, (Resource.ResourceSemiring.one : R) ⊞ c = Resource.ResourceSemiring.one

/-- Under `UnitAbsorbs`, inserting a factor `c` is absorbed by its absence. -/
theorem absorb_cycle (hab : UnitAbsorbs R) (x c y : R) :
    (x ⊠ y) ⊞ (x ⊠ (c ⊠ y)) = x ⊠ y := by
  rw [← Resource.ResourceSemiring.left_distrib]
  have h : y ⊞ (c ⊠ y) = y := by
    have h1 : y ⊞ (c ⊠ y)
        = ((Resource.ResourceSemiring.one : R) ⊞ c) ⊠ y := by
      rw [Resource.ResourceSemiring.right_distrib, Resource.ResourceSemiring.one_mul]
    rw [h1, hab c, Resource.ResourceSemiring.one_mul]
  rw [h]

/-- Weight of the walk `i → w₀ → w₁ → …` with no endpoint condition. -/
def openWeight {n : Nat} (A : Mat n R) : Fin n → List (Fin n) → R
  | _, []      => Resource.ResourceSemiring.one
  | i, k :: ks => A i k ⊠ openWeight A k ks

/-- The vertex a walk from `i` along `w` ends at. -/
def endVertex {n : Nat} : Fin n → List (Fin n) → Fin n
  | i, []      => i
  | _, k :: ks => endVertex k ks

/-- Weights multiply along concatenation. -/
theorem openWeight_append {n : Nat} (A : Mat n R) (i : Fin n) (w₁ w₂ : List (Fin n)) :
    openWeight A i (w₁ ++ w₂)
      = openWeight A i w₁ ⊠ openWeight A (endVertex i w₁) w₂ := by
  induction w₁ generalizing i with
  | nil => exact (Resource.ResourceSemiring.one_mul _).symm
  | cons k ks ih =>
    show A i k ⊠ openWeight A k (ks ++ w₂)
       = (A i k ⊠ openWeight A k ks) ⊠ openWeight A (endVertex k ks) w₂
    rw [ih, Resource.ResourceSemiring.mul_assoc]

/-- **Cycle-cutting.**  If the segment `c`, started where `w₁` ends, returns
    there, then under `UnitAbsorbs` the walk without `c` absorbs the walk with it. -/
theorem cycle_cut (hab : UnitAbsorbs R) {n : Nat} (A : Mat n R) (i : Fin n)
    (w₁ c w₂ : List (Fin n))
    (hc : endVertex (endVertex i w₁) c = endVertex i w₁) :
    openWeight A i (w₁ ++ w₂) ⊞ openWeight A i (w₁ ++ (c ++ w₂))
      = openWeight A i (w₁ ++ w₂) := by
  rw [openWeight_append A i w₁ w₂, openWeight_append A i w₁ (c ++ w₂),
      openWeight_append A (endVertex i w₁) c w₂, hc]
  exact absorb_cycle hab _ _ _

end Resource.Closure
