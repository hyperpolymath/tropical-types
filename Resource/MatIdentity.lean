-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
import Resource.MatAlgebra

/-!
  # Identity laws for matrices over a resource semiring

  Verified: Lean 4.35.0 (pinned via `lean-toolchain`), no Mathlib.

  `matId ⊠ A = A = A ⊠ matId` for every resource algebra, via the Kronecker
  delta sum over `allFins`.  With `Resource.MatAlgebra` this makes `Mat n R`
  a semiring under `matAdd`/`matMul`.  Also `matPow_add`: `A^(p+q) = A^p ⊠ A^q`.
  Textbook results.

  No incomplete-proof tactics, no axiom declarations.
-/

namespace Resource.Closure

open scoped Resource.ResourceSemiring
open scoped Resource.ResourceAlgebra

universe u v

variable {R : Type u} [Resource.ResourceAlgebra R]

private theorem ite_t {α : Sort v} {c : Prop} [inst : Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem ite_f {α : Sort v} {c : Prop} [inst : Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  cases inst with
  | isTrue hc => exact absurd hc h
  | isFalse _ => rfl

private theorem ite_congr_iff {α : Sort v} {c d : Prop} [Decidable c] [Decidable d]
    (h : c ↔ d) (a b : α) : (if c then a else b) = (if d then a else b) := by
  by_cases hc : c
  · rw [ite_t hc, ite_t (h.mp hc)]
  · rw [ite_f hc, ite_f (fun hd => hc (h.mpr hd))]

/-- **Kronecker delta sum**: summing `f k` over all `k`, keeping only `k = i`,
    gives `f i`. -/
theorem lsum_delta : ∀ (n : Nat) (i : Fin n) (f : Fin n → R),
    lsum ((allFins n).map
      (fun k => if i = k then f k else Resource.ResourceSemiring.zero)) = f i := by
  intro n
  induction n with
  | zero => intro i; exact i.elim0
  | succ m ih =>
    intro i f
    simp only [allFins, List.map_cons, List.map_map, lsum_cons]
    match i with
    | ⟨0, h0⟩ =>
      have hz : ((fun k => if (⟨0, h0⟩ : Fin (m + 1)) = k then f k
                  else Resource.ResourceSemiring.zero) ∘ Fin.succ)
              = fun _ => (Resource.ResourceSemiring.zero : R) := by
        funext k
        exact ite_f (fun e => Nat.succ_ne_zero k.val (congrArg Fin.val e).symm) _ _
      rw [hz, lsum_map_zero]
      exact Eq.trans
        (congrArg (fun x => x ⊞ (Resource.ResourceSemiring.zero : R)) (ite_t rfl _ _))
        (Resource.ResourceSemiring.add_zero _)
    | ⟨j + 1, hj⟩ =>
      have hs : ((fun k => if (⟨j + 1, hj⟩ : Fin (m + 1)) = k then f k
                  else Resource.ResourceSemiring.zero) ∘ Fin.succ)
              = fun k => if (⟨j, Nat.lt_of_succ_lt_succ hj⟩ : Fin m) = k
                  then f (Fin.succ k) else Resource.ResourceSemiring.zero := by
        funext k
        exact ite_congr_iff
          ⟨fun e => Fin.ext (Nat.succ.inj (congrArg Fin.val e)),
           fun e => by subst e; rfl⟩ _ _
      rw [hs, ih ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (fun k => f (Fin.succ k))]
      have hne : ¬ ((⟨j + 1, hj⟩ : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩) :=
        fun e => Nat.succ_ne_zero j (congrArg Fin.val e)
      exact Eq.trans
        (congrArg (fun x => x ⊞ f (Fin.succ ⟨j, Nat.lt_of_succ_lt_succ hj⟩)) (ite_f hne _ _))
        (Resource.ResourceSemiring.zero_add _)

/-- The identity matrix is a left identity for `matMul`. -/
theorem matId_matMul {n : Nat} (A : Mat n R) : matMul matId A = A := by
  funext i j
  show lsum ((allFins n).map (fun k =>
        (if i = k then (Resource.ResourceSemiring.one : R)
          else Resource.ResourceSemiring.zero) ⊠ A k j)) = A i j
  have h : (fun k => (if i = k then (Resource.ResourceSemiring.one : R)
              else Resource.ResourceSemiring.zero) ⊠ A k j)
         = (fun k => if i = k then A k j else Resource.ResourceSemiring.zero) := by
    funext k
    by_cases hik : i = k
    · rw [ite_t hik, ite_t hik, Resource.ResourceSemiring.one_mul]
    · rw [ite_f hik, ite_f hik, Resource.ResourceSemiring.zero_mul]
  rw [h]
  exact lsum_delta n i (fun k => A k j)

/-- The identity matrix is a right identity for `matMul`. -/
theorem matMul_matId {n : Nat} (A : Mat n R) : matMul A matId = A := by
  funext i j
  show lsum ((allFins n).map (fun k =>
        A i k ⊠ (if k = j then (Resource.ResourceSemiring.one : R)
          else Resource.ResourceSemiring.zero))) = A i j
  have h : (fun k => A i k ⊠ (if k = j then (Resource.ResourceSemiring.one : R)
              else Resource.ResourceSemiring.zero))
         = (fun k => if j = k then A i k else Resource.ResourceSemiring.zero) := by
    funext k
    by_cases hkj : k = j
    · rw [ite_t hkj, ite_t hkj.symm, Resource.ResourceSemiring.mul_one]
    · rw [ite_f hkj, ite_f (fun e : j = k => hkj e.symm), Resource.ResourceSemiring.mul_zero]
  rw [h]
  exact lsum_delta n j (fun k => A i k)

/-- **Powers add**: `A^(p+q) = A^p ⊠ A^q`.  In graph terms: a walk of length
    `p + q` splits into a walk of length `p` followed by one of length `q`. -/
theorem matPow_add {n : Nat} (A : Mat n R) (p q : Nat) :
    matPow A (p + q) = matMul (matPow A p) (matPow A q) := by
  induction p with
  | zero =>
    rw [Nat.zero_add]
    exact (matId_matMul (matPow A q)).symm
  | succ p ih =>
    have e : p + 1 + q = (p + q) + 1 := by omega
    rw [e]
    show matMul A (matPow A (p + q)) = matMul (matMul A (matPow A p)) (matPow A q)
    rw [ih, matMul_assoc]

/-- `A ⊠ A^p = A^p ⊠ A`: a matrix commutes with its own powers. -/
theorem matPow_succ_right {n : Nat} (A : Mat n R) (p : Nat) :
    matPow A (p + 1) = matMul (matPow A p) A := by
  have h := matPow_add A p 1
  have h1 : matPow A 1 = A := matMul_matId A
  rw [h1] at h
  exact h

end Resource.Closure
