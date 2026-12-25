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

  Also `not_nodup_of_length_gt` (pigeonhole): more than `n` vertices on `n`
  nodes cannot be pairwise distinct.  Proved without core `List.erase` lemmas,
  which depend on `Classical.choice`.

  NOT proved here: the cycle-cutting step (a walk with a repeated vertex is,
  under `Absorb` and an antisymmetric or idempotent order, absorbed by the
  shorter walk with the cycle removed), and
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

/-- `allFins n` has exactly `n` entries. -/
theorem length_allFins : ∀ n : Nat, (allFins n).length = n := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    show ((allFins m).map Fin.succ).length + 1 = m + 1
    rw [List.length_map, ih]

/-- Remove the first occurrence of `x` (local; core's `List.erase` lemmas use
    `Classical.choice`). -/
def rmFirst {α : Type v} [DecidableEq α] (x : α) : List α → List α
  | []      => []
  | y :: ys => if y = x then ys else y :: rmFirst x ys

theorem mem_rmFirst_of_ne {α : Type v} [DecidableEq α] {x y : α} (hne : y ≠ x) :
    ∀ m : List α, y ∈ m → y ∈ rmFirst x m := by
  intro m
  induction m with
  | nil => intro h; cases h
  | cons z zs ih =>
    intro h
    show y ∈ (if z = x then zs else z :: rmFirst x zs)
    cases h with
    | head =>
      rw [if_neg hne]
      exact List.mem_cons_self
    | tail _ h' =>
      by_cases hz : z = x
      · rw [if_pos hz]; exact h'
      · rw [if_neg hz]; exact List.mem_cons_of_mem _ (ih h')

theorem length_rmFirst_of_mem {α : Type v} [DecidableEq α] {x : α} :
    ∀ m : List α, x ∈ m → (rmFirst x m).length + 1 = m.length := by
  intro m
  induction m with
  | nil => intro h; cases h
  | cons z zs ih =>
    intro h
    show (if z = x then zs else z :: rmFirst x zs).length + 1 = zs.length + 1
    by_cases hz : z = x
    · rw [if_pos hz]
    · rw [if_neg hz]
      cases h with
      | head => exact absurd rfl hz
      | tail _ h' =>
        show (rmFirst x zs).length + 1 + 1 = zs.length + 1
        rw [ih h']

/-- A duplicate-free list contained in `m` is no longer than `m`. -/
theorem length_le_of_nodup_subset {α : Type v} [DecidableEq α] :
    ∀ (l m : List α), l.Nodup → (∀ x, x ∈ l → x ∈ m) → l.length ≤ m.length := by
  intro l
  induction l with
  | nil => intro m _ _; exact Nat.zero_le _
  | cons x xs ih =>
    intro m hnd hsub
    have hx : x ∈ m := hsub x List.mem_cons_self
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ y, y ∈ xs → y ∈ rmFirst x m := by
      intro y hy
      have hne : y ≠ x := fun e => hnd'.1 (e ▸ hy)
      exact mem_rmFirst_of_ne hne m (hsub y (List.mem_cons_of_mem _ hy))
    have h1 := ih (rmFirst x m) hnd'.2 hsub'
    have h2 := length_rmFirst_of_mem m hx
    show xs.length + 1 ≤ m.length
    omega

/-- **Pigeonhole.**  A vertex sequence on `n` vertices with more than `n`
    entries repeats a vertex.  In particular the `n + 1` vertices of a walk of
    length `n` (start included) are not pairwise distinct. -/
theorem not_nodup_of_length_gt {n : Nat} (l : List (Fin n)) (h : n < l.length) :
    ¬ l.Nodup := by
  intro hnd
  have hle := length_le_of_nodup_subset l (allFins n) hnd (fun x _ => mem_allFins n x)
  rw [length_allFins] at hle
  omega

end Resource.Closure
