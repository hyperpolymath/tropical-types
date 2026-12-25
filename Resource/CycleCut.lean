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
  * `exists_cycle_of_not_nodup`: a walk whose vertices are not pairwise
    distinct contains a non-empty closed segment.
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

/-- A walk that ends by stepping to `a` ends at `a`. -/
theorem endVertex_snoc {n : Nat} (i : Fin n) (l : List (Fin n)) (a : Fin n) :
    endVertex i (l ++ [a]) = a := by
  induction l generalizing i with
  | nil => rfl
  | cons k ks ih => exact ih k

/-- A list with a duplicate splits around two occurrences of one element. -/
theorem exists_dup_split {α : Type u} [DecidableEq α] :
    ∀ l : List α, ¬ l.Nodup →
      ∃ a l₁ l₂ l₃, l = l₁ ++ (a :: (l₂ ++ (a :: l₃))) := by
  intro l
  induction l with
  | nil => intro h; exact absurd List.nodup_nil h
  | cons x xs ih =>
    intro h
    by_cases hx : x ∈ xs
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
      exact ⟨x, [], s, t, rfl⟩
    · have hxs : ¬ xs.Nodup := fun hnd => h (List.nodup_cons.mpr ⟨hx, hnd⟩)
      obtain ⟨a, l₁, l₂, l₃, e⟩ := ih hxs
      exact ⟨a, x :: l₁, l₂, l₃, by rw [e]; rfl⟩

/-- **Split at a repeat.**  If the vertices `i :: w` of a walk are not pairwise
    distinct, the walk contains a non-empty closed segment `c`. -/
theorem exists_cycle_of_not_nodup {n : Nat} (i : Fin n) (w : List (Fin n))
    (h : ¬ (i :: w).Nodup) :
    ∃ w₁ c w₂, w = w₁ ++ (c ++ w₂) ∧ c ≠ [] ∧
      endVertex (endVertex i w₁) c = endVertex i w₁ := by
  obtain ⟨a, l₁, l₂, l₃, e⟩ := exists_dup_split (i :: w) h
  cases l₁ with
  | nil =>
    injection e with hi hw
    refine ⟨[], l₂ ++ [a], l₃, ?_, ?_, ?_⟩
    · rw [hw, List.nil_append, List.append_assoc]; rfl
    · intro hc; cases l₂ <;> cases hc
    · show endVertex i (l₂ ++ [a]) = i
      rw [endVertex_snoc, hi]
  | cons y l₁' =>
    injection e with _ hw
    refine ⟨l₁' ++ [a], l₂ ++ [a], l₃, ?_, ?_, ?_⟩
    · rw [hw, List.append_assoc, List.append_assoc]; rfl
    · intro hc; cases l₂ <;> cases hc
    · rw [endVertex_snoc, endVertex_snoc]

/-- **Link between the two weights.**  The endpoint-constrained weight is the
    open weight times the delta at the walk's end vertex. -/
theorem walkWeight_eq_openWeight {n : Nat} (A : Mat n R) (i : Fin n)
    (w : List (Fin n)) (j : Fin n) :
    walkWeight A i w j = openWeight A i w ⊠ matId (endVertex i w) j := by
  induction w generalizing i with
  | nil => exact (Resource.ResourceSemiring.one_mul _).symm
  | cons k ks ih =>
    show A i k ⊠ walkWeight A k ks j
       = (A i k ⊠ openWeight A k ks) ⊠ matId (endVertex k ks) j
    rw [ih, Resource.ResourceSemiring.mul_assoc]

/-- **A sum absorbs anything one of its terms absorbs.**  If some `b ∈ l`
    satisfies `b ⊞ a = b`, then `lsum l ⊞ a = lsum l`. -/
theorem lsum_absorb_of_mem (l : List R) (a b : R) (hb : b ∈ l) (hba : b ⊞ a = b) :
    lsum l ⊞ a = lsum l := by
  induction l with
  | nil => cases hb
  | cons x xs ih =>
    show (x ⊞ lsum xs) ⊞ a = x ⊞ lsum xs
    cases hb with
    | head =>
      rw [Resource.ResourceSemiring.add_assoc,
          Resource.ResourceSemiring.add_comm (lsum xs) a,
          ← Resource.ResourceSemiring.add_assoc, hba]
    | tail _ h =>
      rw [Resource.ResourceSemiring.add_assoc, ih h]

/-- With idempotent `⊞`, a term already in a sum can be added again. -/
theorem lsum_add_of_mem (idem : ∀ a : R, a ⊞ a = a) (l : List R) (a : R)
    (ha : a ∈ l) : lsum l ⊞ a = lsum l :=
  lsum_absorb_of_mem l a a ha (idem a)

end Resource.Closure
