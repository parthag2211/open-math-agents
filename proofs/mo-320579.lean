import OMAStatements.S_mo_320579
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Two Pell units give four conjugate products. Two of those are reciprocal
and uniformly bounded after choosing their exponents on the same scale.
The trace errors thus satisfy a quadratic identity, with finitely many
integer shifts accounting for the passage to fractional parts.
-/


open scoped BigOperators

private def pell (d p q : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let (x, y) := pell d p q n
    (p * x + d * q * y, q * x + p * y)

private theorem pell_embed (d p q : ℤ) (r : ℝ) (hr : r ^ 2 = (d : ℝ)) (n : ℕ) :
    ((pell d p q n).1 : ℝ) + ((pell d p q n).2 : ℝ) * r = ((p : ℝ) + (q : ℝ) * r) ^ n := by
  induction n with
  | zero => simp [pell]
  | succ n ih =>
    rw [pow_succ, ← ih]
    simp only [pell, Int.cast_add, Int.cast_mul]
    linear_combination -(q : ℝ) * ((pell d p q n).2 : ℝ) * hr

private theorem sqrt2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private theorem sqrt3sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private theorem sqrt6sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)

private theorem sqrt23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem sqrt26 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
  rw [← sqrt23]
  calc
    Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 3) = (Real.sqrt 2) ^ 2 * Real.sqrt 3 := by ring
    _ = _ := by rw [sqrt2sq]

private theorem sqrt36 : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
  rw [← sqrt23]
  calc
    Real.sqrt 3 * (Real.sqrt 2 * Real.sqrt 3) = (Real.sqrt 3) ^ 2 * Real.sqrt 2 := by ring
    _ = _ := by rw [sqrt3sq]

private noncomputable def alpha : Fin 3 → ℝ := ![Real.sqrt 2, Real.sqrt 3, Real.sqrt 6]

private theorem alpha_pos (i : Fin 3) : 0 < alpha i := by
  fin_cases i <;> simp [alpha, Real.sqrt_pos.2]

private theorem alpha_lt3 (i : Fin 3) : alpha i < 3 := by
  fin_cases i
  · change Real.sqrt 2 < 3
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  · change Real.sqrt 3 < 3
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  · change Real.sqrt 6 < 3
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

private noncomputable def aa : ℝ := 3 + 2 * Real.sqrt 2
private noncomputable def bb : ℝ := 5 + 2 * Real.sqrt 6

private theorem a_gt : 1 < aa := by
  have h := Real.sqrt_nonneg 2
  unfold aa
  linarith

private theorem b_gt : 1 < bb := by
  have h := Real.sqrt_nonneg 6
  unfold bb
  linarith

private theorem b_lt : bb < 11 := by
  have h := alpha_lt3 2
  change Real.sqrt 6 < 3 at h
  unfold bb
  linarith

private theorem a_conj : aa⁻¹ = 3 - 2 * Real.sqrt 2 := by
  have ha : aa ≠ 0 := (zero_lt_one.trans a_gt).ne'
  apply (mul_eq_one_iff_inv_eq₀ ha).1
  dsimp [aa]
  nlinarith [sqrt2sq]

private theorem b_conj : bb⁻¹ = 5 - 2 * Real.sqrt 6 := by
  have hb : bb ≠ 0 := (zero_lt_one.trans b_gt).ne'
  apply (mul_eq_one_iff_inv_eq₀ hb).1
  dsimp [bb]
  nlinarith [sqrt6sq]

private theorem stairs (m : ℕ) : ∃ k : ℕ, bb ^ k ≤ aa ^ m ∧ aa ^ m < bb ^ (k + 1) :=
  exists_nat_pow_near (one_le_pow₀ a_gt.le) b_gt

private theorem ratios (m k : ℕ) (h₁ : bb ^ k ≤ aa ^ m) (h₂ : aa ^ m < bb ^ (k + 1)) :
    let u := aa ^ m * bb ^ k
    let w := (aa⁻¹) ^ m * (bb⁻¹) ^ k
    let v := aa ^ m * (bb⁻¹) ^ k
    let z := (aa⁻¹) ^ m * bb ^ k
    0 ≤ w ∧ w ≤ 1 ∧ 1 ≤ v ∧ v < 11 ∧ 0 ≤ z ∧ z ≤ 1 ∧ v * z = 1 ∧ aa ^ m ≤ u := by
  have hA : 0 < aa ^ m := pow_pos (zero_lt_one.trans a_gt) _
  have hB : 0 < bb ^ k := pow_pos (zero_lt_one.trans b_gt) _
  have hA1 : 1 ≤ aa ^ m := one_le_pow₀ a_gt.le
  have hB1 : 1 ≤ bb ^ k := one_le_pow₀ b_gt.le
  dsimp
  simp only [inv_pow]
  have hwDen : 0 < aa ^ m * bb ^ k := mul_pos hA hB
  have hw1 : 1 ≤ aa ^ m * bb ^ k := one_le_mul_of_one_le_of_one_le hA1 hB1
  have hw : (aa ^ m)⁻¹ * (bb ^ k)⁻¹ = 1 / (aa ^ m * bb ^ k) := by
    rw [← mul_inv, one_div]
  rw [hw, mul_comm (aa ^ m)⁻¹ (bb ^ k)]
  simp only [← div_eq_mul_inv]
  have hv11 : aa ^ m / bb ^ k < 11 := by
    apply (div_lt_iff₀ hB).2
    rw [pow_succ] at h₂
    calc
      aa ^ m < bb ^ k * bb := h₂
      _ < 11 * bb ^ k := by
        rw [mul_comm (11 : ℝ)]
        exact mul_lt_mul_of_pos_left b_lt hB
  refine ⟨by positivity, (div_le_one hwDen).2 hw1, (le_div_iff₀ hB).2 (by simpa using h₁),
    hv11, by positivity, (div_le_one hA).2 h₁, ?_, ?_⟩
  · field_simp
  · simpa using mul_le_mul_of_nonneg_left hB1 hA.le

private theorem trace_identities (m k : ℕ) :
    let r := pell 2 3 2 m
    let s := pell 6 5 2 k
    let n : ℤ := 4 * r.1 * s.1
    let u := aa ^ m * bb ^ k
    let w := (aa⁻¹) ^ m * (bb⁻¹) ^ k
    let v := aa ^ m * (bb⁻¹) ^ k
    let z := (aa⁻¹) ^ m * bb ^ k
    (n : ℝ) = u + w + v + z ∧
      (n : ℝ) * Real.sqrt 2 - ((8 * r.2 * s.1 : ℤ) : ℝ) = 2 * Real.sqrt 2 * (w + z) ∧
      (n : ℝ) * Real.sqrt 3 - ((24 * r.2 * s.2 : ℤ) : ℝ) = 2 * Real.sqrt 3 * (v + z) ∧
      (n : ℝ) * Real.sqrt 6 - ((24 * r.1 * s.2 : ℤ) : ℝ) = 2 * Real.sqrt 6 * (w + v) := by
  let r := pell 2 3 2 m
  let s := pell 6 5 2 k
  have hA : aa ^ m = (r.1 : ℝ) + (r.2 : ℝ) * Real.sqrt 2 := by
    symm
    simpa [aa, r] using pell_embed 2 3 2 (Real.sqrt 2) (by exact_mod_cast sqrt2sq) m
  have hA' : (aa⁻¹) ^ m = (r.1 : ℝ) - (r.2 : ℝ) * Real.sqrt 2 := by
    rw [a_conj]
    symm
    simpa [sub_eq_add_neg, r] using
      pell_embed 2 3 2 (-Real.sqrt 2) (by simp) m
  have hB : bb ^ k = (s.1 : ℝ) + (s.2 : ℝ) * Real.sqrt 6 := by
    symm
    simpa [bb, s] using pell_embed 6 5 2 (Real.sqrt 6) (by exact_mod_cast sqrt6sq) k
  have hB' : (bb⁻¹) ^ k = (s.1 : ℝ) - (s.2 : ℝ) * Real.sqrt 6 := by
    rw [b_conj]
    symm
    simpa [sub_eq_add_neg, s] using
      pell_embed 6 5 2 (-Real.sqrt 6) (by simp) k
  dsimp
  change (↑(4 * r.1 * s.1) : ℝ) = _ ∧ _ ∧ _ ∧ _
  rw [hA, hA', hB, hB']
  push_cast
  refine ⟨by ring, ?_, ?_, ?_⟩
  · linear_combination (4 : ℝ) * (r.2 : ℝ) * (s.1 : ℝ) * sqrt2sq
  · have hprod : Real.sqrt 2 * Real.sqrt 3 * Real.sqrt 6 = 6 := by
      rw [sqrt23, ← pow_two, sqrt6sq]
    linear_combination (4 : ℝ) * (r.2 : ℝ) * (s.2 : ℝ) * hprod
  · linear_combination (4 : ℝ) * (r.1 : ℝ) * (s.2 : ℝ) * sqrt6sq

private noncomputable def affine (shift : Fin 3 → Fin 100) (i : Fin 3) :
    MvPolynomial (Fin 3) ℝ :=
  (MvPolynomial.X i + MvPolynomial.C ((shift i).val : ℝ)) *
    MvPolynomial.C (1 / (2 * alpha i))

private noncomputable def shiftedQuad (shift : Fin 3 → Fin 100) : MvPolynomial (Fin 3) ℝ :=
  (affine shift 1 + affine shift 2 - affine shift 0) *
    (affine shift 1 + affine shift 0 - affine shift 2) - 4

private noncomputable def vanishingPoly : MvPolynomial (Fin 3) ℝ :=
  ∏ s : Fin 3 → Fin 100, shiftedQuad s

private theorem shiftedQuad_nonzero (s : Fin 3 → Fin 100) : shiftedQuad s ≠ 0 := by
  intro hz
  let x : Fin 3 → ℝ := fun i => -((s i).val : ℝ)
  have h := congrArg (MvPolynomial.eval x) hz
  have hh (i : Fin 3) : MvPolynomial.eval x (affine s i) = 0 := by simp [affine, x]
  change MvPolynomial.eval x (shiftedQuad s) = MvPolynomial.eval x 0 at h
  simp only [shiftedQuad, map_add, map_sub, map_mul, map_ofNat, map_zero, hh, add_zero,
    sub_self, zero_mul, zero_sub] at h
  norm_num at h

private theorem vanishingPoly_ne_zero : vanishingPoly ≠ 0 :=
  Finset.prod_ne_zero_iff.2 (fun s _ => shiftedQuad_nonzero s)

private theorem eval_shift_eq (x e : Fin 3 → ℝ) (h₀ : ∀ i, 0 ≤ e i)
    (h₁ : ∀ i, e i < 100) (h : ∀ i, x i = Int.fract (e i)) :
    ∃ shift : Fin 3 → Fin 100, ∀ i, MvPolynomial.eval x (affine shift i) = e i / (2 * alpha i) := by
  have hlt (i : Fin 3) : ⌊e i⌋ < (100 : ℤ) := Int.floor_lt.2 (by simpa using h₁ i)
  have hge (i : Fin 3) : 0 ≤ ⌊e i⌋ := Int.floor_nonneg.mpr (h₀ i)
  let shift : Fin 3 → Fin 100 := fun i => ⟨(⌊e i⌋).toNat, by have := hlt i; omega⟩
  refine ⟨shift, fun i => ?_⟩
  have hs (i : Fin 3) : ((shift i).val : ℝ) = (⌊e i⌋ : ℝ) := by
    have hh := Int.toNat_of_nonneg (hge i)
    exact_mod_cast hh
  simp only [affine, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, h, hs]
  rw [Int.fract, sub_add_cancel, mul_one_div]

private theorem solveAt (m : ℕ) :
    ∃ n : ℤ, aa ^ m ≤ (n : ℝ) ∧
      MvPolynomial.eval (fun i => Int.fract ((n : ℝ) * alpha i)) vanishingPoly = 0 := by
  classical
  obtain ⟨k, h₁, h₂⟩ := stairs m
  let r := pell 2 3 2 m
  let s := pell 6 5 2 k
  let n : ℤ := 4 * r.1 * s.1
  let u := aa ^ m * bb ^ k
  let w := (aa⁻¹) ^ m * (bb⁻¹) ^ k
  let v := aa ^ m * (bb⁻¹) ^ k
  let z := (aa⁻¹) ^ m * bb ^ k
  have hbound : 0 ≤ w ∧ w ≤ 1 ∧ 1 ≤ v ∧ v < 11 ∧ 0 ≤ z ∧ z ≤ 1 ∧ v * z = 1 ∧ aa ^ m ≤ u :=
    ratios m k h₁ h₂
  obtain ⟨hw, hw1, hv1, hv11, hz, hz1, hvz, hu⟩ := hbound
  have htrace : (n : ℝ) = u + w + v + z ∧
      (n : ℝ) * Real.sqrt 2 - ((8 * r.2 * s.1 : ℤ) : ℝ) = 2 * Real.sqrt 2 * (w + z) ∧
      (n : ℝ) * Real.sqrt 3 - ((24 * r.2 * s.2 : ℤ) : ℝ) = 2 * Real.sqrt 3 * (v + z) ∧
      (n : ℝ) * Real.sqrt 6 - ((24 * r.1 * s.2 : ℤ) : ℝ) = 2 * Real.sqrt 6 * (w + v) :=
    trace_identities m k
  obtain ⟨hn, he2, he3, he6⟩ := htrace
  let pair : Fin 3 → ℝ := ![w + z, v + z, w + v]
  let e : Fin 3 → ℝ := fun i => 2 * alpha i * pair i
  let x : Fin 3 → ℝ := fun i => Int.fract ((n : ℝ) * alpha i)
  refine ⟨n, by linarith, ?_⟩
  have hp0 (i : Fin 3) : 0 ≤ pair i := by
    fin_cases i <;> dsimp [pair] <;> linarith
  have hp12 (i : Fin 3) : pair i < 12 := by
    fin_cases i <;> dsimp [pair] <;> linarith
  have hpos (i : Fin 3) : 0 ≤ e i :=
    mul_nonneg (mul_nonneg (by norm_num) (alpha_pos i).le) (hp0 i)
  have hlt (i : Fin 3) : e i < 100 := by
    calc
      e i ≤ 2 * 3 * pair i := by
        apply mul_le_mul_of_nonneg_right _ (hp0 i)
        linarith [alpha_lt3 i]
      _ < 100 := by linarith [hp12 i]
  have hx (i : Fin 3) : x i = Int.fract (e i) := by
    fin_cases i
    · change Int.fract ((n : ℝ) * Real.sqrt 2) =
        Int.fract (2 * Real.sqrt 2 * (w + z))
      rw [← he2, Int.fract_sub_intCast]
    · change Int.fract ((n : ℝ) * Real.sqrt 3) =
        Int.fract (2 * Real.sqrt 3 * (v + z))
      rw [← he3, Int.fract_sub_intCast]
    · change Int.fract ((n : ℝ) * Real.sqrt 6) =
        Int.fract (2 * Real.sqrt 6 * (w + v))
      rw [← he6, Int.fract_sub_intCast]
  obtain ⟨sh, hsh⟩ := eval_shift_eq x e hpos hlt hx
  have heQ (i : Fin 3) : MvPolynomial.eval x (affine sh i) = pair i := by
    rw [hsh i]
    have hh : 2 * alpha i ≠ 0 := mul_ne_zero (by norm_num) (alpha_pos i).ne'
    exact mul_div_cancel_left₀ _ hh
  change MvPolynomial.eval x vanishingPoly = 0
  rw [vanishingPoly, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ sh)
  simp only [shiftedQuad, map_add, map_sub, map_mul, map_ofNat, heQ]
  change ((v + z) + (w + v) - (w + z)) * ((v + z) + (w + z) - (w + v)) - 4 = 0
  linear_combination 4 * hvz

private theorem infinitelyManyZeros :
    {n : ℤ | MvPolynomial.eval (fun i => Int.fract ((n : ℝ) * alpha i)) vanishingPoly = 0}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (B : ℝ) a_gt
  obtain ⟨n, hmn, hn⟩ := solveAt m
  have hbound : n ≤ B := hB hn
  exact (not_lt_of_ge (by exact_mod_cast hbound : (n : ℝ) ≤ B)) (hm.trans_le hmn)
namespace KroneckerRLI

private theorem irrLinear {z : ℝ} (hz : Irrational z) (a b : ℚ)
    (h : (a : ℝ) + (b : ℝ) * z = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b
    simpa using h
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  exfalso
  apply hz
  refine ⟨-a / b, ?_⟩
  push_cast
  apply (div_eq_iff hb').mpr
  linarith

private theorem radicalCoeffs (a b c d : ℚ)
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt 2 + (c : ℝ) * Real.sqrt 3 +
      (d : ℝ) * Real.sqrt 6 = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  have irr2 : Irrational (Real.sqrt 2) := irrational_sqrt_two
  have irr3 : Irrational (Real.sqrt 3) := Nat.prime_three.irrational_sqrt
  have irr6 : Irrational (Real.sqrt 6) := by
    apply irrational_sqrt_ofNat_iff.mpr
    rintro ⟨k, hk⟩
    have hlt : k ≤ 2 := by nlinarith
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> norm_num at hk
  by_cases hcd : c = 0 ∧ d = 0
  · obtain ⟨rfl, rfl⟩ := hcd
    obtain ⟨ha, hb⟩ := irrLinear irr2 a b (by simpa using h)
    exact ⟨ha, hb, rfl, rfl⟩
  have hD : c ^ 2 - 2 * d ^ 2 ≠ 0 := by
    intro hD
    have hreal : (c : ℝ)^2 - 2 * (d : ℝ)^2 = 0 := by exact_mod_cast hD
    have hmul : ((c : ℝ) + (d : ℝ) * Real.sqrt 2) *
        ((c : ℝ) + ((-d : ℚ) : ℝ) * Real.sqrt 2) = 0 := by
      push_cast
      linear_combination hreal - (d : ℝ)^2 * h2
    rcases mul_eq_zero.mp hmul with hc | hd
    · exact hcd (irrLinear irr2 c d hc)
    · simpa using hcd (by simpa using irrLinear irr2 c (-d) hd)
  let x : ℚ := -(a * c - 2 * b * d) / (c ^ 2 - 2 * d ^ 2)
  let y : ℚ := -(b * c - a * d) / (c ^ 2 - 2 * d ^ 2)
  have hx : Real.sqrt 3 = (x : ℝ) + (y : ℝ) * Real.sqrt 2 := by
    have hD' : (c : ℝ)^2 - 2 * (d : ℝ)^2 ≠ 0 := by exact_mod_cast hD
    have hh : (a : ℝ) + (b : ℝ) * Real.sqrt 2 +
        ((c : ℝ) + (d : ℝ) * Real.sqrt 2) * Real.sqrt 3 = 0 := by
      rw [← h23] at h
      linear_combination h
    dsimp [x, y]
    push_cast
    field_simp
    linear_combination ((c : ℝ) - (d : ℝ) * Real.sqrt 2) * hh +
      ((d : ℝ)^2 * Real.sqrt 3 + (b : ℝ) * (d : ℝ)) * h2
  have hrel : ((x ^ 2 + 2 * y ^ 2 - 3 : ℚ) : ℝ) +
      ((2 * x * y : ℚ) : ℝ) * Real.sqrt 2 = 0 := by
    have hsq : ((x : ℝ) + (y : ℝ) * Real.sqrt 2)^2 = 3 := hx ▸ h3
    push_cast
    linear_combination hsq - (y : ℝ)^2 * h2
  have hr := (irrLinear irr2 _ _ hrel).2
  have hxy : x = 0 ∨ y = 0 := by
    rcases mul_eq_zero.mp hr with h1 | h1
    · rcases mul_eq_zero.mp h1 with h0 | h0
      · norm_num at h0
      · exact Or.inl h0
    · exact Or.inr h1
  exfalso
  rcases hxy with hx0 | hy0
  · apply irr6
    refine ⟨2 * y, ?_⟩
    have hs : Real.sqrt 3 = (y : ℝ) * Real.sqrt 2 := by simpa [hx0] using hx
    rw [← h23, hs]
    push_cast
    linear_combination -(y : ℝ) * h2
  · apply irr3
    exact ⟨x, (by simpa [hy0] using hx.symm)⟩

theorem linearIndependentRadicals :
    LinearIndependent ℚ (Fin.cons 1 (![Real.sqrt 2, Real.sqrt 3, Real.sqrt 6] : Fin 3 → ℝ) :
      Fin 4 → ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro g h
  simp [Fin.sum_univ_succ, Rat.smul_def] at h
  have hh : (g 0 : ℝ) + (g 1 : ℝ) * Real.sqrt 2 + (g 2 : ℝ) * Real.sqrt 3 +
      (g 3 : ℝ) * Real.sqrt 6 = 0 := by
    linear_combination h
  obtain ⟨h₀, h₁, h₂, h₃⟩ := radicalCoeffs _ _ _ _ hh
  intro i
  fin_cases i <;> assumption

end KroneckerRLI

theorem OMA.solution : type_of% @OMA.S_mo_320579.main := by
  refine ⟨3, alpha, KroneckerRLI.linearIndependentRadicals,
    vanishingPoly, vanishingPoly_ne_zero, ?_⟩
  exact infinitelyManyZeros
