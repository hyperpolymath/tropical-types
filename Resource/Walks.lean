-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
import Resource.StarFixpoint

/-!
  # Walks characterisation of matrix powers

  Verified: Lean 4.35.0 (pinned via `lean-toolchain`), no Mathlib.

  For every resource algebra, entry `(i,j)` of `A^p` is the `⊞`-sum, over all
  vertex sequences `w` of length `p`, of the weight of the walk that starts at
  `i`, visits `w` in order, and is required to end at `j`
  (`matPow_eq_walkSum`).  Textbook (Carré 1971; Gondran–Minoux 2008).

  A walk is its list of successive vertices *after* the start; the endpoint
  condition is a Kronecker delta in `walkWeight`, so sequences that do not end
  at `j` contribute `zero`.

  NOT proved here: the pigeonhole step (a walk of length `n` on `n` vertices
  repeats a vertex and, under `Absorb`, is absorbed by a shorter walk), and
  hence the hypothesis of `matStar_fixpoint`.

  No incomplete-proof tactics, no axiom declarations.
-/

namespace Resource.Closure

open scoped Resource.ResourceSemiring
open scoped Resource.ResourceAlgebra

universe u v

variable {R : Type u} [Resource.ResourceAlgebra R]

/-- Sums split over append. -/
theorem lsum_append (l₁ l₂ : List R) : lsum (l₁ ++ l₂) = lsum l₁ ⊞ lsum l₂ := by
  induction l₁ with
  | nil => exact (Resource.ResourceSemiring.zero_add _).symm
  | cons x xs ih =>
    show x ⊞ lsum (xs ++ l₂) = (x ⊞ lsum xs) ⊞ lsum l₂
    rw [ih, Resource.ResourceSemiring.add_assoc]

/-- Sums over a `flatMap` are iterated sums. -/
theorem lsum_flatMap {α : Type v} {β : Type v} (l : List α) (g : α → List β)
    (f : β → R) :
    lsum ((l.flatMap g).map f) = lsum (l.map (fun a => lsum ((g a).map f))) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, lsum_append, ih]
    rfl

/-- Weight of the walk `i → w₀ → w₁ → …`, required to end at `j`. -/
def walkWeight {n : Nat} (A : Mat n R) : Fin n → List (Fin n) → Fin n → R
  | i, [],      j => matId i j
  | i, k :: ks, j => A i k ⊠ walkWeight A k ks j

/-- All vertex sequences of length `p`. -/
def allSeqs (n : Nat) : Nat → List (List (Fin n))
  | 0     => [[]]
  | (p+1) => (allFins n).flatMap (fun k => (allSeqs n p).map (fun w => k :: w))

/-- Every sequence in `allSeqs n p` has length `p`. -/
theorem length_of_mem_allSeqs {n : Nat} : ∀ (p : Nat) (w : List (Fin n)),
    w ∈ allSeqs n p → w.length = p := by
  intro p
  induction p with
  | zero =>
    intro w hw
    cases hw with
    | head => rfl
    | tail _ h => cases h
  | succ p ih =>
    intro w hw
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hk
    show w'.length + 1 = p + 1
    rw [ih w' hw']

/-- **Walks characterisation.**  `(A^p)(i,j)` is the sum of the weights of all
    length-`p` walks from `i` to `j`. -/
theorem matPow_eq_walkSum {n : Nat} (A : Mat n R) (p : Nat) (i j : Fin n) :
    matPow A p i j = lsum ((allSeqs n p).map (fun w => walkWeight A i w j)) := by
  induction p generalizing i with
  | zero =>
    show matId i j = matId i j ⊞ Resource.ResourceSemiring.zero
    exact (Resource.ResourceSemiring.add_zero _).symm
  | succ p ih =>
    show lsum ((allFins n).map (fun k => A i k ⊠ matPow A p k j)) = _
    have h1 : (fun k => A i k ⊠ matPow A p k j)
        = (fun k => lsum (((allSeqs n p).map (fun w => k :: w)).map
            (fun w => walkWeight A i w j))) := by
      funext k
      rw [ih k, lsum_mul_left, List.map_map]
      rfl
    rw [h1]
    exact (lsum_flatMap (allFins n) (fun k => (allSeqs n p).map (fun w => k :: w))
      (fun w => walkWeight A i w j)).symm

end Resource.Closure
