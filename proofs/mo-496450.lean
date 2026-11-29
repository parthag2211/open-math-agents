import OMAStatements.S_mo_496450

/-!
The Pell point described in the question has odd abscissa and nonzero integral ordinate.
Its first double has negative 2-adic abscissa valuation. Once an abscissa has
negative valuation, each doubling reduces it by exactly two, so the point has
infinitely many distinct multiples. This gives a proof of the infinite-order
assertion made without proof in the comments of MathOverflow 496450.
-/

namespace Work
open OMA.S_mo_496450
open WeierstrassCurve

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private abbrev v (x : ℚ) : ℤ := padicValRat 2 x

private theorem v2 : v 2 = 1 := padicValRat.self (by decide : 1 < 2)

private theorem v3 : v 3 = 0 := by
  change padicValRat 2 ((3 : ℕ) : ℚ) = 0
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
  rfl

private theorem v_mul {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) :
    v (q * r) = v q + v r := padicValRat.mul hq hr

private theorem v_div {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) :
    v (q / r) = v q - v r := padicValRat.div hq hr

private theorem v_pow (q : ℚ) (k : ℕ) : v (q ^ k) = (k : ℤ) * v q :=
  padicValRat.pow q

private theorem sub_ne_of_v_lt {u w : ℚ} (h : v u < v w) : u - w ≠ 0 := by
  intro e
  have e' := sub_eq_zero.mp e
  rw [e'] at h
  exact (lt_irrefl _ h)

private theorem v_sub_of_lt {u w : ℚ} (hu : u ≠ 0) (hw : w ≠ 0) (h : v u < v w) :
    v (u - w) = v u := by
  have hn := sub_ne_of_v_lt h
  rw [sub_eq_add_neg] at hn ⊢
  exact padicValRat.add_eq_of_lt hn hu (neg_ne_zero.mpr hw) (by simpa using h)

private theorem pell_norm (k : ℕ) :
    ((pell k).1 : ℚ) ^ 2 - 3 * ((pell k).2 : ℚ) ^ 2 = 1 := by
  induction k with
  | zero => norm_num [pell]
  | succ k ih =>
    simp only [pell, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = ((pell k).1 : ℚ) ^ 2 - 3 * ((pell k).2 : ℚ) ^ 2 := by ring
      _ = 1 := ih

private theorem pell_pos (k : ℕ) : 0 < (pell k).1 ∧ (0 < k → 0 < (pell k).2) := by
  induction k with
  | zero => simp [pell]
  | succ k ih =>
    have ha := ih.1
    simp only [pell]
    omega

private theorem coord_equation {k : ℕ} {x y : ℚ} (h : (E k).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 - ((pell k).1 : ℚ) ^ 2 := by
  simpa [E, Affine.equation_iff, sub_eq_add_neg] using h.1

private def abscissaVal {k : ℕ} : (E k).toAffine.Point → ℤ
  | .zero => 0
  | .some x _ _ => v x

private theorem tangentVal {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    v (3 * x ^ 2 / (2 * y)) = 2 * v x - 1 - v y := by
  rw [v_div (mul_ne_zero (by norm_num) (pow_ne_zero _ hx)) (mul_ne_zero (by norm_num) hy),
    v_mul (by norm_num : (3 : ℚ) ≠ 0) (pow_ne_zero _ hx),
    v_mul (by norm_num : (2 : ℚ) ≠ 0) hy, v_pow, v2, v3]
  omega

private theorem doublingVal {k : ℕ} {x y : ℚ} (h : (E k).toAffine.Nonsingular x y)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : 2 * (2 * v x - 1 - v y) < 1 + v x) :
    abscissaVal ((Affine.Point.some x y h) + (Affine.Point.some x y h)) =
      2 * (2 * v x - 1 - v y) := by
  have hvne : y ≠ (E k).toAffine.negY x y := by
    simp only [Affine.negY, E, toAffine, zero_mul, sub_zero]
    intro he
    apply hy
    linarith
  have hs : (E k).toAffine.slope x x y y = 3 * x ^ 2 / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hvne]
    simp only [E, toAffine, Affine.negY, zero_mul, mul_zero, add_zero, sub_zero]
    congr 1
    ring
  rw [Affine.Point.add_self_of_Y_ne hvne]
  change v ((E k).toAffine.addX x x ((E k).toAffine.slope x x y y)) = _
  rw [hs]
  have hform : (E k).toAffine.addX x x (3 * x ^ 2 / (2 * y)) =
      (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x := by
    simp [E, toAffine]
    ring
  rw [hform]
  have hsl : 3 * x ^ 2 / (2 * y) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx)) (mul_ne_zero (by norm_num) hy)
  have ha : v ((3 * x ^ 2 / (2 * y)) ^ 2) = 2 * (2 * v x - 1 - v y) := by
    rw [v_pow, tangentVal hx hy]
    norm_num
  have hb : v (2 * x) = 1 + v x := by
    rw [v_mul (by norm_num : (2 : ℚ) ≠ 0) hx, v2]
  rw [v_sub_of_lt (pow_ne_zero _ hsl) (mul_ne_zero (by norm_num) hx) (by rwa [ha, hb]), ha]

private theorem negative_doubles {k : ℕ} (P : (E k).toAffine.Point) (hP : abscissaVal P < 0) :
    abscissaVal (P + P) = abscissaVal P - 2 := by
  cases P with
  | zero => simp [abscissaVal] at hP
  | some x y h =>
    change v x < 0 at hP
    have hx : x ≠ 0 := by
      rintro rfl
      simp [v] at hP
    have ha : ((pell k).1 : ℚ) ≠ 0 := by exact_mod_cast (pell_pos k).1.ne'
    have hval : v (x ^ 3) < v (((pell k).1 : ℚ) ^ 2) := by
      rw [v_pow, v_pow]
      have hv : 0 ≤ v ((pell k).1 : ℚ) := zero_le_padicValRat_of_nat _
      omega
    have heq := coord_equation h
    have hy : y ≠ 0 := by
      intro he
      exact sub_ne_of_v_lt hval (by simpa [he] using heq.symm)
    have hyv : 2 * v y = 3 * v x := by
      have hsub := v_sub_of_lt (pow_ne_zero 3 hx) (pow_ne_zero 2 ha) hval
      rw [← heq, v_pow, v_pow] at hsub
      simpa using hsub
    rw [doublingVal h hx hy (by omega)]
    change 2 * (2 * v x - 1 - v y) = v x - 2
    omega

private theorem initial (k : ℕ) (hk : 1 ≤ k) :
    ∃ P : (E k).toAffine.Point, abscissaVal P = 0 ∧ abscissaVal (P + P) < 0 := by
  let a := (pell k).1
  let b := (pell k).2
  have hn : (a : ℚ) ^ 2 - 3 * (b : ℚ) ^ 2 = 1 := pell_norm k
  have hnn : a ^ 2 = 1 + 3 * b ^ 2 := by
    exact_mod_cast (show (a : ℚ) ^ 2 = (1 : ℚ) + 3 * (b : ℚ) ^ 2 by linarith)
  have hb : 0 < b := (pell_pos k).2 (by omega)
  let xn : ℕ := a ^ 2 + b ^ 2
  let yn : ℕ := b * (3 * a ^ 2 - b ^ 2)
  let x : ℚ := xn
  let y : ℚ := yn
  have hab : b ^ 2 ≤ 3 * a ^ 2 := by omega
  have hpos : 0 < 3 * a ^ 2 - b ^ 2 := by omega
  have hX : x = (a : ℚ) ^ 2 + (b : ℚ) ^ 2 := by simp [x, xn]
  have hY : y = (b : ℚ) * (3 * (a : ℚ) ^ 2 - (b : ℚ) ^ 2) := by
    simp [y, yn, Nat.cast_sub hab]
  have hxn : xn ≠ 0 := by dsimp [xn]; omega
  have hx : x ≠ 0 := by
    change (xn : ℚ) ≠ 0
    exact_mod_cast hxn
  have hy : y ≠ 0 := by
    change (yn : ℚ) ≠ 0
    exact_mod_cast (Nat.mul_pos hb hpos).ne'
  have hnx : ¬ 2 ∣ xn := by dsimp [xn]; omega
  have hxv : v x = 0 := by
    change padicValRat 2 (xn : ℚ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnx]
    norm_num
  have hyv : 0 ≤ v y := zero_le_padicValRat_of_nat _
  have hpell : y ^ 2 = x ^ 3 - (a : ℚ) ^ 2 := by
    rw [hX, hY]
    calc
      _ = ((a : ℚ) ^ 2 - 3 * (b : ℚ) ^ 2) ^ 2 * (a : ℚ) ^ 2 * (-1) +
            ((a : ℚ) ^ 2 + (b : ℚ) ^ 2) ^ 3 := by ring
      _ = _ := by rw [hn]; ring
  have hN : (E k).toAffine.Nonsingular x y := by
    rw [Affine.nonsingular_iff]
    constructor
    · simpa [Affine.equation_iff, E, a, sub_eq_add_neg] using hpell
    · right
      simp only [E, toAffine, zero_mul, sub_zero]
      intro he
      apply hy
      linarith
  refine ⟨.some x y hN, hxv, ?_⟩
  rw [doublingVal hN hx hy (by omega)]
  omega

private theorem torsion_free_witness {k : ℕ} (P : (E k).toAffine.Point)
    (h0 : abscissaVal P = 0) (h1 : abscissaVal (P + P) < 0) : addOrderOf P = 0 := by
  have hpow (n : ℕ) : (2 ^ (n + 1) : ℕ) • P =
      (2 ^ n : ℕ) • P + (2 ^ n : ℕ) • P := by
    rw [pow_succ, mul_nsmul, two_nsmul]
  have hneg (n : ℕ) : abscissaVal ((2 ^ (n + 1) : ℕ) • P) < 0 := by
    induction n with
    | zero => simpa [pow_one, two_nsmul] using h1
    | succ n ih =>
      rw [hpow, negative_doubles _ ih]
      omega
  have hs (n : ℕ) :
      abscissaVal ((2 ^ (n + 1) : ℕ) • P) < abscissaVal ((2 ^ n : ℕ) • P) := by
    cases n with
    | zero => simpa [pow_zero, one_nsmul, pow_one, two_nsmul, h0] using h1
    | succ n =>
      rw [hpow, negative_doubles _ (hneg n)]
      omega
  have hinj : Function.Injective (fun n : ℕ => (2 ^ n : ℕ) • P) := by
    have ha : StrictAnti (fun n : ℕ => abscissaVal ((2 ^ n : ℕ) • P)) :=
      strictAnti_nat_of_succ_lt hs
    intro i j hij
    exact ha.injective (congrArg abscissaVal hij)
  by_contra ht
  let g (n : ℕ) : Fin (addOrderOf P) := ⟨2 ^ n % addOrderOf P, Nat.mod_lt _ (Nat.pos_of_ne_zero ht)⟩
  apply not_injective_infinite_finite g
  intro i j hij
  apply hinj
  have he := congrArg Fin.val hij
  change 2 ^ i % addOrderOf P = 2 ^ j % addOrderOf P at he
  simpa only [mod_addOrderOf_nsmul] using
    (congrArg (fun z : ℕ => z • P) he)

end Work

theorem OMA.solution : type_of% @OMA.S_mo_496450.main := by
  intro k hk
  obtain ⟨P, h0, h1⟩ := Work.initial k hk
  exact ⟨P, Work.torsion_free_witness P h0 h1⟩
