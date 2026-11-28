import Mathlib

namespace FacetWork

/-- With the deleted entry set to zero, dropping its column preserves the fitted vector. -/
theorem deleted_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) (y : Fin (n + 1) → ℝ) (hy : y i = 0) :
    (A.submatrix id i.succAbove).mulVec (y ∘ i.succAbove) = A.mulVec y := by
  funext r
  change (∑ k, A r (i.succAbove k) * y (i.succAbove k)) = ∑ k, A r k * y k
  rw [Fin.sum_univ_succAbove (fun k => A r k * y k) i, hy, mul_zero, zero_add]

/-- The normal equations on all retained indices are exactly the smaller normal equations. -/
theorem deleted_normal_iff {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (b : Fin m → ℝ) (i : Fin (n + 1)) (y : Fin (n + 1) → ℝ) (hy : y i = 0) :
    (∀ k, k ≠ i → (A.transpose.mulVec (A.mulVec y)) k = (A.transpose.mulVec b) k) ↔
      let B := A.submatrix id i.succAbove
      (B.transpose * B).mulVec (y ∘ i.succAbove) = B.transpose.mulVec b := by
  dsimp only
  rw [← Matrix.mulVec_mulVec, deleted_mulVec A i y hy]
  constructor
  · intro h
    funext k
    exact h (i.succAbove k) (i.succAbove_ne k)
  · intro h k hki
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hki
    exact congrFun h k'

/-- There is a nonnegative padded solution iff the deleted matrix has a nonnegative solution. -/
theorem deleted_nonnegative_solution_iff {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℝ)
    (b : Fin m → ℝ) (i : Fin (n + 1)) :
    (∃ y : Fin (n + 1) → ℝ, y i = 0 ∧ (∀ k, 0 ≤ y k) ∧
        ∀ k, k ≠ i → (A.transpose.mulVec (A.mulVec y)) k = (A.transpose.mulVec b) k) ↔
      let B := A.submatrix id i.succAbove
      ∃ u : Fin n → ℝ, (∀ k, 0 ≤ u k) ∧
        (B.transpose * B).mulVec u = B.transpose.mulVec b := by
  constructor
  · rintro ⟨y, hyi, hy, heq⟩
    exact ⟨y ∘ i.succAbove, fun k => hy (i.succAbove k), (deleted_normal_iff A b i y hyi).mp heq⟩
  · rintro ⟨u, hu, heq⟩
    let y : Fin (n + 1) → ℝ := i.insertNth (α := fun _ => ℝ) 0 u
    have hyi : y i = 0 := Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 u
    have hrestrict : y ∘ i.succAbove = u := funext (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i 0 u)
    refine ⟨y, hyi, ?_, (deleted_normal_iff A b i y hyi).mpr ?_⟩
    · intro k
      by_cases hk : k = i
      · simp [hk, hyi]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        change 0 ≤ (y ∘ i.succAbove) j
        rw [hrestrict]
        exact hu j
    · simpa only [hrestrict] using heq

end FacetWork
