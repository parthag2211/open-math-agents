import OMAStatements.S_mo_58717
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
A polynomial pencil over a characteristic-zero field whose four distinct
constant specializations are squares is constant after removing a common
square factor. The proof counts degrees in a Wronskian. Isolating one of
the original variables then gives a specialization of odd degree.
-/


open Polynomial

section
variable {K : Type*} [Field K]

private theorem Csub_mul (A B : K[X]) (x y : K) :
    (A + C x * B) - (A + C y * B) = C (x - y) * B := by
  rw [map_sub]
  ring

private theorem dvd_B_of_pair {A B D : K[X]} {x y : K} (hxy : x ≠ y)
    (hx : D ∣ A + C x * B) (hy : D ∣ A + C y * B) : D ∣ B := by
  have hc : IsUnit (C (x - y)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hxy))
  exact hc.dvd_mul_left.mp (Csub_mul A B x y ▸ dvd_sub hx hy)

private theorem dvd_A_of_B {A B D : K[X]} {x : K} (hB : D ∣ B)
    (hx : D ∣ A + C x * B) : D ∣ A := by
  simpa using (dvd_sub hx (dvd_mul_of_dvd_right hB (C x)))

private theorem natDegree_sub_of_min (P B : K[X]) (h : P.derivative * B - P * B.derivative ≠ 0) :
    (P.derivative * B - P * B.derivative).natDegree + 1 ≤ P.natDegree + B.natDegree := by
  have hnonempty : 1 ≤ P.natDegree + B.natDegree := by
    by_contra! hl
    have hp : P.natDegree = 0 := by omega
    have hb : B.natDegree = 0 := by omega
    apply h
    simp [Polynomial.derivative_of_natDegree_zero hp, Polynomial.derivative_of_natDegree_zero hb]
  have hP : (P.derivative * B).natDegree + 1 ≤ P.natDegree + B.natDegree := by
    by_cases hp : P.natDegree = 0
    · simpa [Polynomial.derivative_of_natDegree_zero hp] using hnonempty
    · have hm : (P.derivative * B).natDegree ≤ P.derivative.natDegree + B.natDegree :=
        natDegree_mul_le
      have hd := Polynomial.natDegree_derivative_le P
      omega
  have hB : (P * B.derivative).natDegree + 1 ≤ P.natDegree + B.natDegree := by
    by_cases hb : B.natDegree = 0
    · simpa [Polynomial.derivative_of_natDegree_zero hb] using hnonempty
    · have hm : (P * B.derivative).natDegree ≤ P.natDegree + B.derivative.natDegree :=
        natDegree_mul_le
      have hd := Polynomial.natDegree_derivative_le B
      omega
  have hm := natDegree_sub_le (P.derivative * B) (P * B.derivative)
  omega

variable [CharZero K]

private theorem fourSquares_const (A B : K[X])
    (hAB : IsCoprime A B) (c : Fin 4 → K) (hc : Function.Injective c) (g : Fin 4 → K[X])
    (h : ∀ i, A + C (c i) * B = g i ^ 2) :
    A.natDegree = 0 ∧ B.natDegree = 0 := by
  classical
  let p : Fin 4 → K[X] := fun i => A + C (c i) * B
  let W : K[X] := A.derivative * B - A * B.derivative
  have hWrepr (i : Fin 4) : W = (p i).derivative * B - p i * B.derivative := by
    simp only [W, p, derivative_add, derivative_C_mul]
    ring
  have hW : W = 0 := by
    by_contra! hW
    have hp0 (i : Fin 4) : p i ≠ 0 := by
      intro hp
      exact hW (by rw [hWrepr i, hp]; simp)
    have hg0 (i : Fin 4) : g i ≠ 0 := by
      intro hg
      exact hp0 i (by rw [show p i = g i ^ 2 from h i, hg]; simp)
    have hpdiv (i : Fin 4) : g i ∣ p i := by
      rw [show p i = g i ^ 2 from h i, pow_two]
      exact dvd_mul_right _ _
    have hcoprime (i j : Fin 4) (hij : i ≠ j) : IsCoprime (g i) (g j) := by
      apply EuclideanDomain.isCoprime_of_dvd
      · exact fun he => hg0 i he.1
      · intro D hD _ hDi hDj
        have hpi : D ∣ p i := hDi.trans (hpdiv i)
        have hpj : D ∣ p j := hDj.trans (hpdiv j)
        have hb := dvd_B_of_pair (hc.ne hij) hpi hpj
        exact hD (hAB.isUnit_of_dvd' (dvd_A_of_B hb hpi) hb)
    have hdiv (i : Fin 4) : g i ∣ W := by
      rw [hWrepr i]
      have hd : g i ∣ (p i).derivative := by
        rw [show p i = g i ^ 2 from h i, derivative_sq, mul_comm (C 2) (g i)]
        exact (dvd_mul_right _ _).mul_right _
      exact dvd_sub (hd.mul_right B) ((hpdiv i).mul_right B.derivative)
    have hprod : (∏ i : Fin 4, g i) ∣ W := by
      apply Finset.prod_dvd_of_coprime
      · exact fun i _ j _ hij => hcoprime i j hij
      · exact fun i _ => hdiv i
    have hdeglower : (∑ i : Fin 4, (g i).natDegree) ≤ W.natDegree := by
      simpa [natDegree_prod _ _ (fun i _ => hg0 i)] using natDegree_le_of_dvd hprod hW
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun i : Fin 4 => (p i).natDegree)
      Finset.univ_nonempty
    have hmin (i : Fin 4) : (p j).natDegree ≤ (p i).natDegree := hj i (by simp)
    have hdegupper : W.natDegree + 1 ≤ (p j).natDegree + B.natDegree := by
      rw [hWrepr j] at hW ⊢
      exact natDegree_sub_of_min _ _ hW
    have hcount (i : Fin 4) : (p i).natDegree = 2 * (g i).natDegree := by
      rw [show p i = g i ^ 2 from h i, natDegree_pow]
    have hsum : (∑ i : Fin 4, (p i).natDegree) = 2 * ∑ i : Fin 4, (g i).natDegree := by
      simp_rw [hcount, Finset.mul_sum]
    have hpair (i : Fin 4) (hij : i ≠ j) : B.natDegree ≤ max (p i).natDegree (p j).natDegree := by
      have hd := natDegree_sub_le (p i) (p j)
      rw [show p i - p j = C (c i - c j) * B from Csub_mul _ _ _ _,
        natDegree_C_mul (sub_ne_zero.mpr (hc.ne hij))] at hd
      exact hd
    have hlower : 2 * ((p j).natDegree + B.natDegree) ≤ ∑ i : Fin 4, (p i).natDegree := by
      by_cases hlt : (p j).natDegree < B.natDegree
      · have hh (i : Fin 4) (hij : i ≠ j) : B.natDegree ≤ (p i).natDegree := by
          have hd := hpair i hij
          omega
        have hjm : j ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ _
        have hcard : (Finset.univ.erase j).card = 3 := by
          simp
        have hsumB : 3 * B.natDegree ≤
            ∑ i ∈ Finset.univ.erase j, (p i).natDegree := by
          calc
            3 * B.natDegree = ∑ _i ∈ Finset.univ.erase j, B.natDegree := by simp [hcard]
            _ ≤ ∑ i ∈ Finset.univ.erase j, (p i).natDegree :=
              Finset.sum_le_sum (fun i hi => hh i (Finset.mem_erase.mp hi).1)
        have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin 4)) (fun i => (p i).natDegree) hjm
        omega
      · rw [Fin.sum_univ_four]
        have h0 := hmin 0
        have h1 := hmin 1
        have h2 := hmin 2
        have h3 := hmin 3
        omega
    omega
  have hmul : A.derivative * B = A * B.derivative := sub_eq_zero.mp hW
  have ha : A ∣ A.derivative := hAB.dvd_of_dvd_mul_right (hmul ▸ dvd_mul_right A B.derivative)
  have hb : B ∣ B.derivative := hAB.symm.dvd_of_dvd_mul_left (hmul ▸ dvd_mul_left B A.derivative)
  exact ⟨derivative_eq_zero.mp (dvd_derivative_iff.mp ha),
    derivative_eq_zero.mp (dvd_derivative_iff.mp hb)⟩

set_option maxHeartbeats 1000000 in
private theorem cross_impossible (A B : K[X]) (hB : B ≠ 0) (c : Fin 4 → K)
    (hc : Function.Injective c) (hs : ∀ i : Fin 4, IsSquare (A + C (c i) * B)) :
    ¬ IsSquare (A + X * B) := by
  classical
  intro hsX
  choose q hq using hs
  have hq' (i : Fin 4) : A + C (c i) * B = q i ^ 2 := by simpa [pow_two] using hq i
  let d := GCDMonoid.gcd (q 0) (q 1)
  have hd : d ≠ 0 := by
    by_contra! hd
    have h0 : q 0 = 0 := by simpa [d, hd] using (gcd_dvd_left (q 0) (q 1))
    have h1 : q 1 = 0 := by simpa [d, hd] using (gcd_dvd_right (q 0) (q 1))
    have h₀ : A + C (c 0) * B = 0 := by simpa [h0] using hq' 0
    have h₁ : A + C (c 1) * B = 0 := by simpa [h1] using hq' 1
    have h' := Csub_mul A B (c 0) (c 1)
    rw [h₀, h₁, sub_self] at h'
    rcases mul_eq_zero.mp h'.symm with he | he
    · exact (hc.ne (by decide : (0 : Fin 4) ≠ 1)) (sub_eq_zero.mp (C_eq_zero.mp he))
    · exact hB he
  have hd0 : d ∣ q 0 := gcd_dvd_left _ _
  have hd1 : d ∣ q 1 := gcd_dvd_right _ _
  have hdA0 : d ^ 2 ∣ A + C (c 0) * B := hq' 0 ▸ pow_dvd_pow_of_dvd hd0 2
  have hdA1 : d ^ 2 ∣ A + C (c 1) * B := hq' 1 ▸ pow_dvd_pow_of_dvd hd1 2
  have hb := dvd_B_of_pair (hc.ne (by decide : (0 : Fin 4) ≠ 1)) hdA0 hdA1
  have ha := dvd_A_of_B hb hdA0
  obtain ⟨A', hA'⟩ := ha
  obtain ⟨B', hB'⟩ := hb
  let g : Fin 4 → K[X] := fun i => q i / d
  have hg (i : Fin 4) : q i = d * g i := by
    have hdi : d ^ 2 ∣ q i ^ 2 := by
      rw [← hq' i]
      exact dvd_add ⟨A', hA'⟩ (dvd_mul_of_dvd_right ⟨B', hB'⟩ (C (c i)))
    exact (EuclideanDomain.mul_div_cancel' hd
      ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hdi)).symm
  have h' (i : Fin 4) : A' + C (c i) * B' = g i ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    calc
      d ^ 2 * (A' + C (c i) * B') = A + C (c i) * B := by rw [hA', hB']; ring
      _ = q i ^ 2 := hq' i
      _ = d ^ 2 * g i ^ 2 := by rw [hg i, mul_pow]
  have hb' : B' ≠ 0 := by intro hz; exact hB (by simp [hB', hz])
  have hcop : IsCoprime A' B' := by
    have h01 : IsCoprime (g 0) (g 1) := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hd
    have hpow : IsCoprime (g 0 ^ 2) (g 1 ^ 2) := h01.pow
    apply EuclideanDomain.isCoprime_of_dvd
    · exact fun he => hb' he.2
    · intro D hD _ hda hdb
      have hh (i : Fin 4) : D ∣ g i ^ 2 := by
        rw [← h' i]
        exact dvd_add hda (dvd_mul_of_dvd_right hdb _)
      exact hD (hpow.isUnit_of_dvd' (hh 0) (hh 1))
  obtain ⟨hAdeg, hBdeg⟩ := fourSquares_const A' B' hcop c hc g h'
  obtain ⟨Q, hQ⟩ := hsX
  have hQ' : A + X * B = Q ^ 2 := by simpa [pow_two] using hQ
  have hdeg_one : (A' + X * B').natDegree = 1 := by
    have hx : ((X : K[X]) * B').natDegree = 1 := by
      rw [natDegree_mul X_ne_zero hb', natDegree_X, hBdeg, add_zero]
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega), hx]
  have hnon : A' + X * B' ≠ 0 := by
    intro he
    simp [he] at hdeg_one
  have hQsq : Q ^ 2 = d ^ 2 * (A' + X * B') := by rw [← hQ', hA', hB']; ring
  have hh := congrArg natDegree hQsq
  rw [natDegree_pow, natDegree_mul (pow_ne_zero 2 hd) hnon, natDegree_pow, hdeg_one] at hh
  omega
end
/-- Isolate variable zero, and view all other variables as constants in the fraction field. -/
private theorem splitSquares
    (noFour : ∀ (K : Type) [Field K] [CharZero K]
      (A B : Polynomial K) (c : Fin 4 → K),
      B ≠ 0 → Function.Injective c →
      (∀ i, IsSquare (A + Polynomial.C (c i) * B)) →
      ¬ IsSquare (A + Polynomial.X * B)) :
    ∀ (n : ℕ) (_hn : 4 < n) (S T : MvPolynomial (Fin n) ℚ),
      T ≠ 0 → (∀ i, IsSquare (S + MvPolynomial.X i * T)) → False := by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    intro S T hT hsq
    let R := MvPolynomial (Fin m) ℚ
    let K := FractionRing R
    let co : R →+* K := algebraMap R K
    let iso := MvPolynomial.finSuccEquiv ℚ m
    let f := (Polynomial.mapRingHom co).comp iso.toRingHom
    let A := f S
    let B := f T
    let j : Fin 4 → Fin m := Fin.castLE (by omega)
    let c : Fin 4 → K := fun i => co (MvPolynomial.X (j i))
    have hco : Function.Injective co := IsFractionRing.injective R K
    let : CharZero R := charZero_of_injective_ringHom (MvPolynomial.C_injective (Fin m) ℚ)
    let : CharZero K := charZero_of_injective_ringHom hco
    have hf : Function.Injective f :=
      (Polynomial.map_injective co hco).comp iso.injective
    have hB : B ≠ 0 := by
      intro h
      apply hT
      apply hf
      simpa [B] using h
    have hc : Function.Injective c := by
      intro a b h
      apply Fin.ext
      change (j a).val = (j b).val
      exact congrArg Fin.val (MvPolynomial.X_injective (hco h))
    have hs : ∀ i, IsSquare (A + Polynomial.C (c i) * B) := by
      intro i
      obtain ⟨v, hv⟩ := hsq ((j i).succ)
      refine ⟨f v, ?_⟩
      have hx : f (MvPolynomial.X ((j i).succ)) = Polynomial.C (c i) := by
        change Polynomial.map co (iso (MvPolynomial.X ((j i).succ))) = _
        simp [iso, c, MvPolynomial.finSuccEquiv_X_succ]
      simpa only [map_add, map_mul, hx, A, B] using congrArg f hv
    have hz : IsSquare (A + Polynomial.X * B) := by
      obtain ⟨v, hv⟩ := hsq 0
      refine ⟨f v, ?_⟩
      have hx : f (MvPolynomial.X 0) = Polynomial.X := by
        change Polynomial.map co (iso (MvPolynomial.X 0)) = _
        simp [iso, MvPolynomial.finSuccEquiv_X_zero]
      simpa only [map_add, map_mul, hx, A, B] using congrArg f hv
    exact noFour K A B c hB hc hs hz


private theorem allSquareOfSymmetry (n : ℕ) (hn : 0 < n)
    (S T : MvPolynomial (Fin n) ℚ) (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hq : IsSquare (S + MvPolynomial.X (⟨0, hn⟩ : Fin n) * T)) :
    ∀ i, IsSquare (S + MvPolynomial.X i * T) := by
  intro i
  obtain ⟨q, hq⟩ := hq
  let e := Equiv.swap (⟨0, hn⟩ : Fin n) i
  let f : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ := MvPolynomial.rename e
  refine ⟨f q, ?_⟩
  have hX : f (MvPolynomial.X (⟨0, hn⟩ : Fin n)) = MvPolynomial.X i := by
    simp [f, e]
  have hfs : f S = S := hS e
  have hft : f T = T := hT e
  simpa only [map_add, map_mul, hX, hfs, hft] using congrArg f hq


private theorem solutionFromNoFour
    (noFour : ∀ (K : Type) [Field K] [CharZero K]
      (A B : Polynomial K) (c : Fin 4 → K),
      B ≠ 0 → Function.Injective c →
      (∀ i, IsSquare (A + Polynomial.C (c i) * B)) →
      ¬ IsSquare (A + Polynomial.X * B)) :
    (type_of% @OMA.S_mo_58717.main) := by
  intro n hn h
  obtain ⟨S, T, hS, hT, hT0, hsq⟩ := h
  exact splitSquares noFour n hn S T hT0 (allSquareOfSymmetry n (by omega) S T hS hT hsq)

theorem OMA.solution : type_of% @OMA.S_mo_58717.main := by
  apply solutionFromNoFour
  intro K _ _ A B c hB hc hs
  exact cross_impossible A B hB c hc hs
