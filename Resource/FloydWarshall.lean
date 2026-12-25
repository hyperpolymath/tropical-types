-- SPDX-License-Identifier: MPL-2.0
-- SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
import Resource.StarLeast
import Resource.TwinBridge

/-!
  # Floyd–Warshall over a resource semiring

  Verified: Lean 4.35.0 (pinned via `lean-toolchain`), no Mathlib.

  * `fwStep k D` — one elimination step with pivot `k`:
    `D'(i,j) = D(i,j) ⊞ D(i,k) ⊠ D(k,j)`.
  * `floydWarshall A` — start from `I ⊞ A` and eliminate every vertex once,
    in the order of `allFins n`.  An executable function (`foldl` over a
    list); `Resource.FloydWarshallExamples` evaluates it.
  * `floydWarshall_eq_matStar`: **`floydWarshall A = matStar A` when the unit
    absorbs** (`UnitAbsorbs`, `one ⊞ c = one`).

  This is the classical correctness theorem for Floyd–Warshall (Floyd 1962,
  Warshall 1962, Roy 1959) in its semiring form (Carré; Gondran–Minoux;
  Lehmann 1977) for semirings whose unit absorbs, where the pivot's own star
  is `one` and can be omitted from the step.  Not new mathematics.

  Proof: antisymmetry of the canonical order.  `floydWarshall A ≤ matStar A`
  because `I ⊞ A ≤ A*` and `A*` is transitive (`A* ⊠ A* ≤ A*`), which every
  step preserves.  `matStar A ≤ floydWarshall A` because the result `F` is
  transitive through every eliminated vertex (the invariant `TransThrough`),
  hence `I ⊞ A ⊠ F ≤ F`, and the star is the least pre-fixed point.  The
  pivot order plays no role in the proof.

  What is NOT covered: the general (Lehmann/Kleene) algorithm with the pivot
  star `D(k,k)*` in the step, in-place update, complexity, and negative
  weights.  `floydWarshall_ne_matStar_maxplus` shows the theorem is false
  without `UnitAbsorbs` (at max-plus with a positive cycle), although
  max-plus is idempotent and satisfies `Closure.Absorb`.

  No incomplete-proof tactics, no axiom declarations.
-/

namespace Resource.Closure

open scoped Resource.ResourceSemiring
open scoped Resource.ResourceAlgebra
open Resource (canonicalLe canonicalLe_trans canonicalLe_mul_le_mul_left
  canonicalLe_mul_le_mul_right)

universe u

variable {R : Type u} [Resource.ResourceAlgebra R]

-- ── Canonical-order toolkit (scalars) ────────────────────────────────────────

theorem cle_add_left (idem : ∀ a : R, a ⊞ a = a) (a b : R) : canonicalLe a (a ⊞ b) := by
  show a ⊞ (a ⊞ b) = a ⊞ b
  rw [← Resource.ResourceSemiring.add_assoc, idem]

theorem cle_add_right (idem : ∀ a : R, a ⊞ a = a) (a b : R) : canonicalLe b (a ⊞ b) := by
  show b ⊞ (a ⊞ b) = a ⊞ b
  rw [Resource.ResourceSemiring.add_comm a b, ← Resource.ResourceSemiring.add_assoc, idem]

theorem cle_join {a b c : R} (ha : canonicalLe a c) (hb : canonicalLe b c) :
    canonicalLe (a ⊞ b) c := by
  show (a ⊞ b) ⊞ c = c
  have hb' : b ⊞ c = c := hb
  have ha' : a ⊞ c = c := ha
  rw [Resource.ResourceSemiring.add_assoc, hb', ha']

theorem cle_mul {a b c d : R} (hab : canonicalLe a b) (hcd : canonicalLe c d) :
    canonicalLe (a ⊠ c) (b ⊠ d) :=
  canonicalLe_trans _ _ _ (canonicalLe_mul_le_mul_right a b hab c)
    (canonicalLe_mul_le_mul_left c d hcd b)

/-- When the unit absorbs, a middle factor can only make a product smaller. -/
theorem cle_mul_drop (hab : UnitAbsorbs R) (x c y : R) :
    canonicalLe (x ⊠ (c ⊠ y)) (x ⊠ y) := by
  show (x ⊠ (c ⊠ y)) ⊞ (x ⊠ y) = x ⊠ y
  rw [Resource.ResourceSemiring.add_comm]
  exact absorb_cycle hab x c y

theorem cle_lsum {l : List R} {c : R} (h : ∀ x, x ∈ l → canonicalLe x c) :
    canonicalLe (lsum l) c := by
  induction l with
  | nil => exact Resource.ResourceSemiring.zero_add c
  | cons x xs ih =>
    exact cle_join (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem cle_of_mem_lsum (idem : ∀ a : R, a ⊞ a = a) {l : List R} {x : R} (hx : x ∈ l) :
    canonicalLe x (lsum l) := by
  show x ⊞ lsum l = lsum l
  rw [Resource.ResourceSemiring.add_comm]
  exact lsum_add_of_mem idem l x hx

private theorem mul4 (x y z w : R) : (x ⊠ y) ⊠ (z ⊠ w) = x ⊠ ((y ⊠ z) ⊠ w) := by
  rw [Resource.ResourceSemiring.mul_assoc x y (z ⊠ w),
      ← Resource.ResourceSemiring.mul_assoc y z w]

/-- A product of two binary sums is below `T` when its four terms are. -/
theorem cle_prod_of_four {a b c d T : R}
    (t1 : canonicalLe (a ⊠ c) T) (t2 : canonicalLe (a ⊠ d) T)
    (t3 : canonicalLe (b ⊠ c) T) (t4 : canonicalLe (b ⊠ d) T) :
    canonicalLe ((a ⊞ b) ⊠ (c ⊞ d)) T := by
  have e : (a ⊞ b) ⊠ (c ⊞ d) = ((a ⊠ c) ⊞ (a ⊠ d)) ⊞ ((b ⊠ c) ⊞ (b ⊠ d)) := by
    rw [Resource.ResourceSemiring.right_distrib,
        Resource.ResourceSemiring.left_distrib a c d,
        Resource.ResourceSemiring.left_distrib b c d]
  rw [e]
  exact cle_join (cle_join t1 t2) (cle_join t3 t4)

-- ── The algorithm ────────────────────────────────────────────────────────────

/-- One Floyd–Warshall elimination step with pivot `k`. -/
def fwStep {n : Nat} (k : Fin n) (D : Mat n R) : Mat n R :=
  fun i j => D i j ⊞ (D i k ⊠ D k j)

/-- Eliminate the pivots of `ks` in order. -/
def fwRun {n : Nat} (ks : List (Fin n)) (D : Mat n R) : Mat n R :=
  ks.foldl (fun D k => fwStep k D) D

/-- **Floyd–Warshall**: start from `I ⊞ A`, eliminate every vertex once. -/
def floydWarshall {n : Nat} (A : Mat n R) : Mat n R :=
  fwRun (allFins n) (matAdd matId A)

-- ── Steps only increase ──────────────────────────────────────────────────────

theorem le_fwStep (idem : ∀ a : R, a ⊞ a = a) {n : Nat} (k : Fin n) (D : Mat n R)
    (i j : Fin n) : canonicalLe (D i j) (fwStep k D i j) :=
  cle_add_left idem _ _

theorem le_fwRun (idem : ∀ a : R, a ⊞ a = a) {n : Nat} :
    ∀ (ks : List (Fin n)) (D : Mat n R) (i j : Fin n),
      canonicalLe (D i j) (fwRun ks D i j) := by
  intro ks
  induction ks with
  | nil => intro D i j; exact idem _
  | cons k ks ih =>
    intro D i j
    exact canonicalLe_trans _ _ _ (le_fwStep idem k D i j) (ih (fwStep k D) i j)

-- ── Steps stay below any transitive upper bound ──────────────────────────────

theorem fwStep_le {n : Nat} (S : Mat n R)
    (hS : ∀ i k j, canonicalLe (S i k ⊠ S k j) (S i j))
    (k : Fin n) (D : Mat n R) (hD : ∀ i j, canonicalLe (D i j) (S i j))
    (i j : Fin n) : canonicalLe (fwStep k D i j) (S i j) :=
  cle_join (hD i j) (canonicalLe_trans _ _ _ (cle_mul (hD i k) (hD k j)) (hS i k j))

theorem fwRun_le {n : Nat} (S : Mat n R)
    (hS : ∀ i k j, canonicalLe (S i k ⊠ S k j) (S i j)) :
    ∀ (ks : List (Fin n)) (D : Mat n R), (∀ i j, canonicalLe (D i j) (S i j)) →
      ∀ i j, canonicalLe (fwRun ks D i j) (S i j) := by
  intro ks
  induction ks with
  | nil => intro D hD; exact hD
  | cons k ks ih =>
    intro D hD
    exact ih (fwStep k D) (fwStep_le S hS k D hD)

-- ── The transitivity invariant ───────────────────────────────────────────────

/-- `D` is transitive through every vertex satisfying `P`:
    `D(i,l) ⊠ D(l,j) ≤ D(i,j)`. -/
def TransThrough {n : Nat} (P : Fin n → Prop) (D : Mat n R) : Prop :=
  ∀ l, P l → ∀ i j, canonicalLe (D i l ⊠ D l j) (D i j)

/-- After eliminating `k`, the matrix is transitive through `k`. -/
theorem fwStep_trans_pivot (hab : UnitAbsorbs R) {n : Nat} (k : Fin n) (D : Mat n R)
    (i j : Fin n) :
    canonicalLe (fwStep k D i k ⊠ fwStep k D k j) (fwStep k D i j) := by
  have idem := unitAbsorbs_idem hab
  have hu : canonicalLe (D i k ⊠ D k j) (D i j ⊞ (D i k ⊠ D k j)) := cle_add_right idem _ _
  have hdrop : ∀ c : R, canonicalLe (D i k ⊠ (c ⊠ D k j)) (D i j ⊞ (D i k ⊠ D k j)) :=
    fun c => canonicalLe_trans _ _ _ (cle_mul_drop hab _ c _) hu
  show canonicalLe ((D i k ⊞ (D i k ⊠ D k k)) ⊠ (D k j ⊞ (D k k ⊠ D k j)))
        (D i j ⊞ (D i k ⊠ D k j))
  refine cle_prod_of_four hu (hdrop _) ?_ ?_
  · rw [Resource.ResourceSemiring.mul_assoc]; exact hdrop _
  · rw [mul4]; exact hdrop _

/-- Eliminating `k` keeps transitivity through a vertex `l` that already had it. -/
theorem fwStep_trans_old (hab : UnitAbsorbs R) {n : Nat} (k : Fin n) (D : Mat n R)
    (l : Fin n) (h : ∀ x y, canonicalLe (D x l ⊠ D l y) (D x y)) (i j : Fin n) :
    canonicalLe (fwStep k D i l ⊠ fwStep k D l j) (fwStep k D i j) := by
  have idem := unitAbsorbs_idem hab
  have hu : canonicalLe (D i k ⊠ D k j) (D i j ⊞ (D i k ⊠ D k j)) := cle_add_right idem _ _
  have hd : canonicalLe (D i j) (D i j ⊞ (D i k ⊠ D k j)) := cle_add_left idem _ _
  show canonicalLe ((D i l ⊞ (D i k ⊠ D k l)) ⊠ (D l j ⊞ (D l k ⊠ D k j)))
        (D i j ⊞ (D i k ⊠ D k j))
  refine cle_prod_of_four (canonicalLe_trans _ _ _ (h i j) hd) ?_ ?_ ?_
  · rw [← Resource.ResourceSemiring.mul_assoc]
    exact canonicalLe_trans _ _ _ (canonicalLe_mul_le_mul_right _ _ (h i k) _) hu
  · rw [Resource.ResourceSemiring.mul_assoc]
    exact canonicalLe_trans _ _ _ (canonicalLe_mul_le_mul_left _ _ (h k j) _) hu
  · rw [mul4]
    exact canonicalLe_trans _ _ _
      (canonicalLe_mul_le_mul_left _ _ (canonicalLe_mul_le_mul_right _ _ (h k k) _) _)
      (canonicalLe_trans _ _ _ (cle_mul_drop hab _ _ _) hu)

theorem fwStep_transThrough (hab : UnitAbsorbs R) {n : Nat} (k : Fin n)
    (P : Fin n → Prop) (D : Mat n R) (hD : TransThrough P D) :
    TransThrough (fun l => l = k ∨ P l) (fwStep k D) := by
  intro l hl i j
  cases hl with
  | inl e => rw [e]; exact fwStep_trans_pivot hab k D i j
  | inr hP => exact fwStep_trans_old hab k D l (hD l hP) i j

/-- **The invariant.**  After eliminating the pivots `ks`, the matrix is
    transitive through every one of them (in whatever order). -/
theorem fwRun_transThrough (hab : UnitAbsorbs R) {n : Nat} :
    ∀ (ks : List (Fin n)) (P : Fin n → Prop) (D : Mat n R), TransThrough P D →
      TransThrough (fun l => l ∈ ks ∨ P l) (fwRun ks D) := by
  intro ks
  induction ks with
  | nil =>
    intro P D hD l hl
    cases hl with
    | inl h => cases h
    | inr h => exact hD l h
  | cons k ks ih =>
    intro P D hD l hl
    have h := ih (fun l => l = k ∨ P l) (fwStep k D) (fwStep_transThrough hab k P D hD)
    apply h l
    cases hl with
    | inl hm =>
      cases List.mem_cons.mp hm with
      | inl e => exact Or.inr (Or.inl e)
      | inr hm' => exact Or.inl hm'
    | inr hP => exact Or.inr (Or.inr hP)

-- ── The star is transitive ───────────────────────────────────────────────────

/-- `A* ⊠ A* ≤ A*` when the unit absorbs. -/
theorem matStar_mul_matStar_le (hab : UnitAbsorbs R) {n : Nat} (A : Mat n R) :
    MatLe (matMul (matStar A) (matStar A)) (matStar A) := by
  have idem := unitAbsorbs_idem hab
  have hfix := matStar_fixpoint_of_unitAbsorbs hab A
  have hpre : MatLe (matAdd matId (matMul A (matStar A))) (matStar A) := by
    rw [← hfix]; exact MatLe.refl idem _
  have hAS : MatLe (matMul A (matStar A)) (matStar A) := MatLe.of_join_right idem hpre
  have key : ∀ p, MatLe (matMul (matPowSum A p) (matStar A)) (matStar A) := by
    intro p
    induction p with
    | zero =>
      show MatLe (matMul matZero (matStar A)) (matStar A)
      rw [zero_matMul]; exact matZero_add _
    | succ p ih =>
      rw [matPowSum_succ_right, matMul_add_right, matId_matMul, matMul_assoc]
      exact MatLe.join (MatLe.refl idem _)
        (MatLe.trans (MatLe.mul_left hAS (matPowSum A p)) ih)
  exact key n

-- ── Correctness ──────────────────────────────────────────────────────────────

/-- **Floyd–Warshall computes the Kleene star** when the unit absorbs. -/
theorem floydWarshall_eq_matStar (hab : UnitAbsorbs R) {n : Nat} (A : Mat n R) :
    floydWarshall A = matStar A := by
  have idem := unitAbsorbs_idem hab
  have hfix := matStar_fixpoint_of_unitAbsorbs hab A
  have hpre : MatLe (matAdd matId (matMul A (matStar A))) (matStar A) := by
    rw [← hfix]; exact MatLe.refl idem _
  have hIS : MatLe matId (matStar A) := MatLe.of_join_left idem hpre
  have hAS : MatLe (matMul A (matStar A)) (matStar A) := MatLe.of_join_right idem hpre
  have hA : MatLe A (matStar A) := by
    have h := MatLe.mul_left hIS A
    rw [matMul_matId] at h
    exact MatLe.trans h hAS
  -- the star is entrywise transitive
  have hStr : ∀ i k j, canonicalLe (matStar A i k ⊠ matStar A k j) (matStar A i j) := by
    intro i k j
    have hmem : matStar A i k ⊠ matStar A k j
        ∈ (allFins n).map (fun k => matStar A i k ⊠ matStar A k j) :=
      List.mem_map.mpr ⟨k, mem_allFins n k, rfl⟩
    exact canonicalLe_trans _ _ _ (cle_of_mem_lsum idem hmem)
      (matLe_entry (matStar_mul_matStar_le hab A) i j)
  -- F ≤ A*
  have hFS : MatLe (floydWarshall A) (matStar A) :=
    matLe_of_entry (fwRun_le (matStar A) hStr (allFins n) (matAdd matId A)
      (fun i j => cle_join (matLe_entry hIS i j) (matLe_entry hA i j)))
  -- A* ≤ F, by leastness
  have hIF : MatLe matId (floydWarshall A) :=
    matLe_of_entry (fun i j => canonicalLe_trans _ _ _ (cle_add_left idem _ _)
      (le_fwRun idem (allFins n) (matAdd matId A) i j))
  have hAF : ∀ i j, canonicalLe (A i j) (floydWarshall A i j) :=
    fun i j => canonicalLe_trans _ _ _ (cle_add_right idem (matId i j) (A i j))
      (le_fwRun idem (allFins n) (matAdd matId A) i j)
  have hTr : TransThrough (fun l => l ∈ allFins n ∨ False) (floydWarshall A) :=
    fwRun_transThrough hab (allFins n) (fun _ => False) (matAdd matId A)
      (fun _ h => absurd h id)
  have hAFF : MatLe (matMul A (floydWarshall A)) (floydWarshall A) := by
    apply matLe_of_entry
    intro i j
    show canonicalLe (lsum ((allFins n).map (fun k => A i k ⊠ floydWarshall A k j)))
      (floydWarshall A i j)
    apply cle_lsum
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact canonicalLe_trans _ _ _ (canonicalLe_mul_le_mul_right _ _ (hAF i k) _)
      (hTr k (Or.inl (mem_allFins n k)) i j)
  have hSF : MatLe (matStar A) (floydWarshall A) :=
    matStar_le_of_prefixpoint idem A (floydWarshall A) (MatLe.join hIF hAFF)
  exact MatLe.antisymm hFS hSF

end Resource.Closure

namespace Resource.Closure.Witness

open Resource.Closure
open Hyperpolymath.Tropical
open Resource.TwinBridge (loop1)

/-- **`UnitAbsorbs` cannot be dropped.**  At max-plus (idempotent, and
    satisfying `Closure.Absorb`) the `1 × 1` matrix `[1]` has
    `floydWarshall [1] = [2]` but `matStar [1] = [0]`.  With a positive cycle
    no star exists at all (`Resource.TwinBridge.maxplus_powSum_strict`), so
    neither side is "the" closure; the two functions simply disagree. -/
theorem floydWarshall_ne_matStar_maxplus :
    floydWarshall loop1 ≠ matStar loop1 := by
  intro e
  have := congrFun (congrFun e ⟨0, Nat.succ_pos 0⟩) ⟨0, Nat.succ_pos 0⟩
  revert this
  decide

/-- The two values, for the record. -/
theorem floydWarshall_loop1 :
    floydWarshall loop1 ⟨0, Nat.succ_pos 0⟩ ⟨0, Nat.succ_pos 0⟩ = Tropical.val 2 := by
  decide

theorem matStar_loop1 :
    matStar loop1 ⟨0, Nat.succ_pos 0⟩ ⟨0, Nat.succ_pos 0⟩ = Tropical.val 0 := by
  decide

end Resource.Closure.Witness
