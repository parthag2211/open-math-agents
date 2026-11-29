import OMAStatements.S_oeis_a349325

/-!
The finite parity word is built by making the ideal slopes alternately rise above
and fall below 1. Starting even gives an even number of strict crossings;
starting odd gives an odd number. In either case the word ends below 1.

A parity word of length L with r odd steps has affine formula
2^L y = 3^r x + C. If r > 0, then C is a unit modulo 3, and powers of 2
represent every unit modulo 3^r. We can therefore prescribe an arbitrarily large
power of two for y. Reading the affine formula backward checks the intended
parity at each step. Taking x large enough makes the slopes determine all the
strict prefix inequalities. The power-of-two tail stays below x.
-/

namespace A349325Proof

def slopeNext (p : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  ((if b then 3 else 1) * p.1, 2 * p.2)

def slopeAt (w : List Bool) (i : ℕ) : ℕ × ℕ :=
  (w.take i).foldl slopeNext (1, 1)

def crossesSlope (p q : ℕ × ℕ) : Prop :=
  (p.1 < p.2 ∧ q.2 < q.1) ∨ (q.1 < q.2 ∧ p.2 < p.1)

instance (p q : ℕ × ℕ) : Decidable (crossesSlope p q) := by
  unfold crossesSlope; infer_instance

def countSlope (p : ℕ × ℕ) : List Bool → ℕ
  | [] => 0
  | b :: w => (if crossesSlope p (slopeNext p b) then 1 else 0) +
      countSlope (slopeNext p b) w

end A349325Proof

namespace A349325Proof

private def WellSlope (p : ℕ × ℕ) : Prop := p.1 % 2 = 1 ∧ p.2 % 2 = 0 ∧ 0 < p.2

private theorem wellNext {p : ℕ × ℕ} (hp : WellSlope p) (b : Bool) :
    WellSlope (slopeNext p b) := by
  rcases p with ⟨a,d⟩
  simp only [WellSlope] at hp ⊢
  cases b <;> simp only [slopeNext, Bool.false_eq_true, if_true, if_false, one_mul] <;> omega

private theorem wellUnequal {p : ℕ × ℕ} (hp : WellSlope p) : p.1 ≠ p.2 := by
  intro h
  unfold WellSlope at hp
  omega

private theorem wellFold (p : ℕ × ℕ) (w : List Bool) (hp : WellSlope p) :
    WellSlope (w.foldl slopeNext p) := by
  induction w generalizing p with
  | nil => simpa
  | cons b w ih => exact ih _ (wellNext hp b)

private theorem countAppend (p : ℕ × ℕ) (u v : List Bool) :
    countSlope p (u ++ v) = countSlope p u + countSlope (u.foldl slopeNext p) v := by
  induction u generalizing p with
  | nil => simp [countSlope]
  | cons b u ih => simp [countSlope, ih, Nat.add_assoc]

private theorem climbAux (N a d : ℕ) (hw : WellSlope (a,d))
    (hbelow : a < d) (hmax : d * 2 ^ N < a * 3 ^ N) :
    ∃ w : List Bool, countSlope (a,d) w = 1 ∧
      (w.foldl slopeNext (a,d)).2 < (w.foldl slopeNext (a,d)).1 := by
  induction N generalizing a d with
  | zero => simp at hmax; omega
  | succ N ih =>
    have hnew : WellSlope (3*a,2*d) := wellNext hw true
    rcases lt_or_gt_of_ne (wellUnequal hnew) with hh | hh
    · have hrem : (2*d) * 2 ^ N < (3*a) * 3 ^ N := by
        rw [pow_succ, pow_succ] at hmax
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hmax
      obtain ⟨w, hc, hf⟩ := ih (3*a) (2*d) hnew hh hrem
      refine ⟨true :: w, ?_, hf⟩
      have hc0 : ¬ crossesSlope (a,d) (slopeNext (a,d) true) := by
        change ¬ ((a < d ∧ 2*d < 3*a) ∨ (3*a < 2*d ∧ d < a))
        change 3*a < 2*d at hh
        omega
      simp only [countSlope, hc0, if_false, zero_add]
      exact hc
    · refine ⟨[true], ?_, hh⟩
      have hc1 : crossesSlope (a,d) (slopeNext (a,d) true) := Or.inl ⟨hbelow, hh⟩
      simp [countSlope, hc1]

private theorem fallAux (N a d : ℕ) (hw : WellSlope (a,d))
    (habove : d < a) (hmax : a < d * 2 ^ N) :
    ∃ w : List Bool, countSlope (a,d) w = 1 ∧
      (w.foldl slopeNext (a,d)).1 < (w.foldl slopeNext (a,d)).2 := by
  induction N generalizing a d with
  | zero => simp at hmax; omega
  | succ N ih =>
    have hnew : WellSlope (a,2*d) := by simpa [slopeNext] using wellNext hw false
    rcases lt_or_gt_of_ne (wellUnequal hnew) with hh | hh
    · refine ⟨[false], ?_, ?_⟩
      · have hc1 : crossesSlope (a,d) (slopeNext (a,d) false) := by
          apply Or.inr
          simpa [slopeNext] using And.intro hh habove
        simp [countSlope, hc1]
      · simpa [List.foldl, slopeNext] using hh
    · have hrem : a < (2*d) * 2 ^ N := by
        rw [pow_succ] at hmax
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hmax
      obtain ⟨w, hc, hf⟩ := ih a (2*d) hnew hh hrem
      have he : slopeNext (a,d) false = (a,2*d) := by simp [slopeNext]
      refine ⟨false :: w, ?_, ?_⟩
      · have hc0 : ¬ crossesSlope (a,d) (slopeNext (a,d) false) := by
          rw [he]
          change ¬ ((a < d ∧ 2*d < a) ∨ (a < 2*d ∧ d < a))
          change 2*d < a at hh
          omega
        rw [countSlope, if_neg hc0, he, hc, zero_add]
      · simpa [List.foldl, he] using hf

private theorem climb (p : ℕ × ℕ) (hw : WellSlope p) (hbelow : p.1 < p.2) :
    ∃ w : List Bool, countSlope p w = 1 ∧
      (w.foldl slopeNext p).2 < (w.foldl slopeNext p).1 := by
  obtain ⟨a,d⟩ := p
  apply climbAux (2*d) a d hw hbelow
  have ha : 1 ≤ a := by
    have := hw.1
    dsimp at this
    omega
  have h1 : d * 2 ^ (2*d) < 2^d * 2 ^ (2*d) :=
    Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
  have h2 : 2^d * 2 ^ (2*d) ≤ 3 ^ (2*d) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide : 2 * 2^2 ≤ 3^2) d
  have h3 := Nat.mul_le_mul_right (3 ^ (2*d)) ha
  simpa using h1.trans_le (h2.trans (by simpa using h3))

private theorem fall (p : ℕ × ℕ) (hw : WellSlope p) (habove : p.2 < p.1) :
    ∃ w : List Bool, countSlope p w = 1 ∧
      (w.foldl slopeNext p).1 < (w.foldl slopeNext p).2 := by
  obtain ⟨a,d⟩ := p
  apply fallAux a a d hw habove
  have hd : 1 ≤ d := hw.2.2
  exact Nat.lt_two_pow_self.trans_le (by simpa using Nat.mul_le_mul_right (2 ^ a) hd)

private theorem repeatWaves (r : ℕ) (p : ℕ × ℕ) (hw : WellSlope p) (hbelow : p.1 < p.2) :
    ∃ w : List Bool, countSlope p w = 2*r ∧
      (w.foldl slopeNext p).1 < (w.foldl slopeNext p).2 := by
  induction r generalizing p with
  | zero => exact ⟨[], rfl, hbelow⟩
  | succ r ih =>
    obtain ⟨u, hu, up⟩ := climb p hw hbelow
    obtain ⟨v, hv, down⟩ := fall _ (wellFold p u hw) up
    obtain ⟨w, hc, hf⟩ := ih _ (wellFold _ v (wellFold p u hw)) down
    refine ⟨u ++ v ++ w, ?_, ?_⟩
    · simp only [countAppend, List.foldl_append, hu, hv, hc]; omega
    · simpa only [List.foldl_append] using hf

theorem slopeWord (c : ℕ) :
    ∃ w : List Bool, countSlope (1,1) w = c ∧
      (slopeAt w w.length).1 < (slopeAt w w.length).2 := by

  rcases Nat.mod_two_eq_zero_or_one c with hc | hc
  · obtain ⟨w, hcount, hend⟩ := repeatWaves (c/2) (1,2) (by norm_num [WellSlope]) (by decide)
    refine ⟨false :: w, ?_, ?_⟩
    · have hzero : ¬ crossesSlope (1,1) (slopeNext (1,1) false) := by decide
      rw [countSlope, if_neg hzero]
      change 0 + countSlope (1,2) w = c
      rw [hcount]
      omega
    · simpa [slopeAt, slopeNext] using hend
  · obtain ⟨v, hv, hmid⟩ := fall (3,2) (by norm_num [WellSlope]) (by decide)
    obtain ⟨w, hcount, hend⟩ := repeatWaves (c/2) _ (wellFold (3,2) v (by norm_num [WellSlope])) hmid
    refine ⟨true :: (v ++ w), ?_, ?_⟩
    · have hzero : ¬ crossesSlope (1,1) (slopeNext (1,1) true) := by decide
      rw [countSlope, if_neg hzero]
      change 0 + countSlope (3,2) (v ++ w) = c
      rw [countAppend, hv, hcount]
      omega
    · unfold slopeAt
      rw [List.take_length]
      simpa [slopeNext, List.foldl_append] using hend

end A349325Proof

namespace A349325Proof

private theorem unit2_order (r : ℕ) :
    let g := ZMod.unitOfCoprime (n := 3 ^ (r+1)) 2
      ((show Nat.Coprime 2 3 by decide).pow_right _)
    orderOf g = 2 * 3^r := by
  dsimp
  let g := ZMod.unitOfCoprime (n := 3 ^ (r+1)) 2
    ((show Nat.Coprime 2 3 by decide).pow_right _)
  change orderOf g = _
  have h₄ : orderOf (g^2) = 3^r := by
    rw [← orderOf_injective _ Units.coeHom_injective, map_pow, Units.coeHom_apply]
    have hg : (g : ZMod (3^(r+1))) = 2 := by simp [g]
    rw [hg, show (2 : ZMod (3^(r+1)))^2 = 1 + 3 by ring]
    exact ZMod.orderOf_one_add_prime Nat.prime_three (by decide) r
  have hdiv : 3 ∣ 3^(r+1) := dvd_pow_self _ (by omega)
  let g₃ := ZMod.unitsMap hdiv g
  have hg₃ : (g₃ : ZMod 3) = 2 := by
    change ZMod.castHom hdiv (ZMod 3) (g : ZMod (3^(r+1))) = _
    rw [show (g : ZMod (3^(r+1))) = ((2 : ℕ) : ZMod (3^(r+1))) from ZMod.coe_unitOfCoprime _ _,
      map_natCast, Nat.cast_ofNat]
  have hg₃order : orderOf g₃ = 2 := by
    rw [← orderOf_injective _ Units.coeHom_injective]
    rw [Units.coeHom_apply, hg₃]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have hd : 2 ∣ orderOf g := hg₃order ▸ orderOf_map_dvd (ZMod.unitsMap hdiv) g
  rw [orderOf_pow, Nat.gcd_eq_right hd] at h₄
  calc
    orderOf g = orderOf g / 2 * 2 := (Nat.div_mul_cancel hd).symm
    _ = 2 * 3^r := by rw [h₄, mul_comm]

theorem twoPow_mod_threePow_unbounded (r b N : ℕ) (hb : r = 0 ∨ ¬ 3 ∣ b) :
    ∃ q ≥ N, 2^q ≡ b [MOD 3^r] := by
  cases r with
  | zero => exact ⟨N, le_rfl, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ r =>
    let m := 3^(r+1)
    let _ : NeZero m := ⟨by exact pow_ne_zero _ (by decide)⟩
    let g := ZMod.unitOfCoprime (n := m) 2
      ((show Nat.Coprime 2 3 by decide).pow_right _)
    have hnot : ¬ 3 ∣ b := hb.resolve_left (by omega)
    let x := ZMod.unitOfCoprime (n := m) b
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hnot).symm.pow_right _)
    have hcard : Fintype.card (ZMod m)ˣ = orderOf g := by
      rw [ZMod.card_units_eq_totient, show orderOf g = 2 * 3^r from unit2_order r]
      change (3^(r+1)).totient = _
      rw [Nat.totient_prime_pow_succ Nat.prime_three]
      norm_num [mul_comm]
    have hsurj : Function.Surjective (fun i : Fin (orderOf g) => g^i.val) := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simpa using hcard.symm⟩ |>.2
      intro i j hij
      exact Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt hij)
    obtain ⟨i, hi⟩ := hsurj x
    let q := i.val + N * orderOf g
    refine ⟨q, ?_, ?_⟩
    · have hgpos : 0 < orderOf g := orderOf_pos g
      exact (Nat.le_mul_of_pos_right N hgpos).trans (Nat.le_add_left _ _)
    · have hq : g^q = x := by
        dsimp only [q]
        rw [pow_add, Nat.mul_comm N, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
        exact hi
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa [g, x] using congrArg (fun y : (ZMod m)ˣ => (y : ZMod m)) hq

end A349325Proof

namespace A349325Proof

open OMA.S_oeis_a349325

private def oddSteps : List Bool → ℕ
  | [] => 0
  | b :: w => oddSteps w + if b then 1 else 0

private def aMul (w : List Bool) : ℕ := 3 ^ oddSteps w

private def cAdd : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then aMul w else 0) + 2 * cAdd w

private theorem aMul_pos (w : List Bool) : 0 < aMul w := by unfold aMul; positivity

private theorem aMul_cons (b : Bool) (w : List Bool) :
    aMul (b::w) = (if b then 3 else 1) * aMul w := by
  cases b <;> simp [aMul, oddSteps, pow_succ, mul_comm]

private theorem aMul_mod_two (w : List Bool) : aMul w % 2 = 1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [aMul_cons, Nat.mul_mod, ih]
    cases b <;> decide

private theorem cAdd_zero (w : List Bool) (h : oddSteps w = 0) : cAdd w = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · have h' : oddSteps w = 0 := by simpa [oddSteps] using h
      simp [cAdd, ih h']
    · simp [oddSteps] at h

private theorem cAdd_unit (w : List Bool) : oddSteps w = 0 ∨ ¬ 3 ∣ cAdd w := by
  induction w with
  | nil => exact Or.inl rfl
  | cons b w ih =>
    cases b
    · rcases ih with hz | hu
      · exact Or.inl (by simpa [oddSteps] using hz)
      · right
        intro hd
        have ht := Nat.mod_eq_zero_of_dvd hd
        change (0 + 2 * cAdd w) % 3 = 0 at ht
        exact hu (Nat.dvd_of_mod_eq_zero (by omega))
    · right
      rcases ih with hz | hu
      · have ha : aMul w = 1 := by simp [aMul, hz]
        simp [cAdd, ha, cAdd_zero w hz]
      · have hz : oddSteps w ≠ 0 := by
          intro hz
          exact hu (cAdd_zero w hz ▸ dvd_zero 3)
        intro hd
        have ha : 3 ∣ aMul w := dvd_pow_self 3 hz
        have hp := Nat.mod_eq_zero_of_dvd ha
        have ht := Nat.mod_eq_zero_of_dvd hd
        change (aMul w + 2 * cAdd w) % 3 = 0 at ht
        rw [Nat.add_mod, hp, zero_add, Nat.mod_mod] at ht
        exact hu (Nat.dvd_of_mod_eq_zero (by omega))

private theorem step_parity_formula (b : Bool) (x : ℕ) (hx : 1 < x)
    (hp : x % 2 = if b then 1 else 0) :
    2 * step x = (if b then 3 else 1) * x + (if b then 1 else 0) := by
  cases b <;> unfold step <;> simp only [show x ≠ 1 by omega, if_false,
    Bool.false_eq_true, if_true, one_mul, add_zero] at hp ⊢
  · rw [if_pos hp]; omega
  · rw [if_neg (by omega)]; omega

private theorem realize_cons (b : Bool) (w : List Bool) (x y : ℕ)
    (hx : 2 ^ ((b::w).length+1) ≤ x)
    (h : 2 ^ (b::w).length * y = aMul (b::w) * x + cAdd (b::w)) :
    2 ^ (w.length+1) ≤ step x ∧
      2 ^ w.length * y = aMul w * step x + cAdd w ∧
      2 * step x = (if b then 3 else 1) * x + (if b then 1 else 0) := by
  have hpar : x % 2 = if b then 1 else 0 := by
    rw [List.length_cons, pow_succ, aMul_cons, mul_assoc] at h
    have he : (((if b then 3 else 1) * (aMul w * x)) + cAdd (b::w)) % 2 = 0 := by
      rw [← mul_assoc, ← h]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_mul_right 2 y) _)
    rw [Nat.add_mod] at he
    have hax : (aMul w * x) % 2 = x % 2 := by
      rw [Nat.mul_mod, aMul_mod_two, one_mul, Nat.mod_mod]
    cases b
    · simp only [Bool.false_eq_true, if_false, one_mul, cAdd, zero_add] at he ⊢
      rw [hax] at he
      omega
    · simp only [if_true, cAdd] at he ⊢
      rw [Nat.mul_mod, hax] at he
      have hcp : (aMul w + 2 * cAdd w) % 2 = 1 := by
        have ha := aMul_mod_two w
        omega
      rw [hcp] at he
      omega
  have hxbig : 2 * 2 ^ (w.length+1) ≤ x := by
    simpa only [List.length_cons, pow_succ' 2 (w.length+1)] using hx
  have hge : 0 < 2 ^ (w.length+1) := by positivity
  have hf := step_parity_formula b x (by omega) hpar
  refine ⟨?_, ?_, hf⟩
  · cases b <;> simp at hf <;> omega
  · simp only [List.length_cons, pow_succ, aMul_cons, cAdd] at h
    cases b
    · simp only [Bool.false_eq_true, if_false, one_mul, zero_add, add_zero] at h hf
      nlinarith only [h, hf, congrArg (aMul w * ·) hf]
    · simp only [if_true] at h hf
      nlinarith only [h, hf, congrArg (aMul w * ·) hf]

private theorem realizePrefixes (w : List Bool) (x y : ℕ) (hx : 2 ^ (w.length+1) ≤ x)
    (h : 2 ^ w.length * y = aMul w * x + cAdd w) :
    ∀ i ≤ w.length, 2 ^ i * (step^[i]) x = aMul (w.take i) * x + cAdd (w.take i) := by
  induction w generalizing x y with
  | nil =>
    intro i hi
    have : i = 0 := by simpa using hi
    subst i
    simp [aMul, oddSteps, cAdd]
  | cons b w ih =>
    intro i hi
    cases i with
    | zero => simp [aMul, oddSteps, cAdd]
    | succ i =>
      obtain ⟨hx', h', hf⟩ := realize_cons b w x y hx h
      have hi' : i ≤ w.length := Nat.le_of_succ_le_succ hi
      have hp := ih _ _ hx' h' i hi'
      simp only [Function.iterate_succ_apply, pow_succ, List.take_succ_cons, aMul_cons, cAdd]
      cases b
      · simp only [Bool.false_eq_true, if_false, one_mul, zero_add, add_zero] at hf ⊢
        nlinarith only [hp, hf, congrArg (aMul (w.take i) * ·) hf]
      · simp only [if_true] at hf ⊢
        nlinarith only [hp, hf, congrArg (aMul (w.take i) * ·) hf]

private theorem slopeFold (w : List Bool) (p : ℕ × ℕ) :
    w.foldl slopeNext p = (aMul w * p.1, 2 ^ w.length * p.2) := by
  induction w generalizing p with
  | nil => simp [aMul, oddSteps]
  | cons b w ih =>
    rw [List.foldl_cons, ih, aMul_cons, List.length_cons, pow_succ]
    simp only [slopeNext]
    congr 1 <;> ring

private theorem slopePrefix (w : List Bool) (i : ℕ) (hi : i ≤ w.length) :
    slopeAt w i = (aMul (w.take i), 2 ^ i) := by
  rw [slopeAt, slopeFold, List.length_take, min_eq_left hi]
  simp

theorem realizeBelowAbove (w : List Bool) (M : ℕ) :
    ∃ n q : ℕ, M < n ∧ 0 < n ∧
      (step^[w.length]) n = 2 ^ q ∧
      (∀ i ≤ w.length, ((step^[i]) n < n ↔ (slopeAt w i).1 < (slopeAt w i).2) ∧
        (n < (step^[i]) n ↔ (slopeAt w i).2 < (slopeAt w i).1)) := by
  let B := (Finset.range (w.length+1)).sup fun i => cAdd (w.take i)
  let K := M + B + 2 ^ (w.length+1) + 1
  obtain ⟨t, ht, hmod⟩ := twoPow_mod_threePow_unbounded (oddSteps w) (cAdd w)
      (w.length + aMul w * K + cAdd w) (cAdd_unit w)
  have htL : w.length ≤ t := by omega
  let q := t - w.length
  have hq : w.length + q = t := by dsimp [q]; omega
  have hbig : aMul w * K + cAdd w < 2^t := (by omega : aMul w * K + cAdd w ≤ t).trans_lt Nat.lt_two_pow_self
  have hm : 2^t % aMul w = cAdd w % aMul w := hmod
  let n := 2^t / aMul w - cAdd w / aMul w
  have hlarge : K < n := by
    have h₁ := Nat.mod_add_div (2^t) (aMul w)
    have h₂ := Nat.mod_add_div (cAdd w) (aMul w)
    rw [hm] at h₁
    have hle : cAdd w / aMul w ≤ 2^t / aMul w := Nat.div_le_div_right (by omega)
    have hn : n + cAdd w / aMul w = 2^t / aMul w := Nat.sub_add_cancel hle
    have hnn := congrArg (aMul w * ·) hn
    nlinarith only [h₁, h₂, hnn, hbig, aMul_pos w]
  have heq : 2 ^ w.length * 2 ^ q = aMul w * n + cAdd w := by
    rw [← pow_add, hq]
    have h₁ := Nat.mod_add_div (2^t) (aMul w)
    have h₂ := Nat.mod_add_div (cAdd w) (aMul w)
    rw [hm] at h₁
    have hle : cAdd w / aMul w ≤ 2^t / aMul w := Nat.div_le_div_right (by omega)
    have hn : n + cAdd w / aMul w = 2^t / aMul w := Nat.sub_add_cancel hle
    have hnn := congrArg (aMul w * ·) hn
    nlinarith only [h₁, h₂, hnn]
  have hK : K = M + B + 2 ^ (w.length+1) + 1 := rfl
  have hstart : 2 ^ (w.length + 1) ≤ n := by
    apply Nat.le_trans _ hlarge.le
    rw [hK]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ 1)
  have hn0 : 0 < n := (by positivity : 0 < 2 ^ (w.length + 1)).trans_le hstart
  have hMK : M ≤ K := by
    rw [hK]
    exact ((Nat.le_add_right M B).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have hBK : B ≤ K := by
    rw [hK]
    exact ((Nat.le_add_left B M).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  have hprefix := realizePrefixes w n (2^q) hstart heq
  have hlast : (step^[w.length]) n = 2 ^ q := by
    have hl := hprefix _ le_rfl
    rw [List.take_length, ← heq] at hl
    exact (Nat.mul_left_cancel_iff (by positivity : 0 < 2 ^ w.length)).mp hl
  refine ⟨n, q, ?_, hn0, hlast, ?_⟩
  · exact hMK.trans_lt hlarge
  · intro i hi
    rw [slopePrefix w i hi]
    have hcB : cAdd (w.take i) ≤ B :=
      Finset.le_sup (f := fun i => cAdd (w.take i)) (b := i) (Finset.mem_range.mpr (by omega))
    have hc : cAdd (w.take i) < n := (hcB.trans hBK).trans_lt hlarge
    have hfi := hprefix i hi
    have hD : 0 < 2 ^ i := by positivity
    have hscale_lt : (step^[i]) n < n ↔ 2 ^ i * (step^[i]) n < 2 ^ i * n := by
      exact (Nat.mul_lt_mul_left hD).symm
    have hscale_gt : n < (step^[i]) n ↔ 2 ^ i * n < 2 ^ i * (step^[i]) n := by
      exact (Nat.mul_lt_mul_left hD).symm
    rw [hscale_lt, hscale_gt, hfi]
    by_cases hi₀ : i = 0
    · subst i
      simp [aMul, oddSteps, cAdd]
    have hneq : aMul (w.take i) ≠ 2 ^ i := by
      intro hcontr
      have hz := aMul_mod_two (w.take i)
      have h2 : 2 ∣ 2 ^ i := dvd_pow_self 2 hi₀
      rw [hcontr, Nat.mod_eq_zero_of_dvd h2] at hz
      omega
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · have ht : (aMul (w.take i)+1) * n ≤ 2 ^ i * n :=
        Nat.mul_le_mul_right n (by omega)
      have ha : aMul (w.take i) * n + cAdd (w.take i) < 2 ^ i * n := by
        nlinarith only [ht, hc]
      simp [hlt, ha, not_lt_of_gt hlt, not_lt_of_gt ha]
    · have ht : 2 ^ i * n < aMul (w.take i) * n := Nat.mul_lt_mul_of_pos_right hgt hn0
      have ha : 2 ^ i * n < aMul (w.take i) * n + cAdd (w.take i) := by omega
      simp [hgt, ha, not_lt_of_gt hgt, not_lt_of_gt ha]

end A349325Proof
namespace A349325Proof

open OMA.S_oeis_a349325

theorem step_power_two_succ (q : ℕ) : step (2^(q+1)) = 2^q := by
  unfold step
  rw [pow_succ]
  have h : 0 < (2 : ℕ)^q := pow_pos (by decide) _
  rw [if_neg (by omega), if_pos (by omega)]
  omega

theorem iterate_pow_two (q j : ℕ) : (step^[j]) (2^q) = 2^(q-j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    cases h : q-j with
    | zero =>
      have h' : q-(j+1) = 0 := by omega
      simp [h', step]
    | succ i =>
      have h' : q-(j+1) = i := by omega
      rw [h', step_power_two_succ]

theorem tail_below {n L q : ℕ} (hL : (step^[L]) n = 2^q) (hb : 2^q < n)
    {j : ℕ} (hj : L ≤ j) : (step^[j]) n < n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm, Function.iterate_add_apply, hL, iterate_pow_two]
  exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans_lt hb

theorem crossings_below {n L q : ℕ}
    (hL : (step^[L]) n = 2^q) (hb : 2^q < n) : ∀ j ≥ L, ¬ Crosses n j := by
  intro j hj h
  have h₁ := tail_below hL hb hj
  have h₂ := tail_below hL hb (j:=j+1) (by omega)
  rcases h with h | h
  · exact h₂.not_gt h.2
  · exact h₁.not_gt h.2

private theorem countSlope_eq_sum (p : ℕ × ℕ) (w : List Bool) :
    countSlope p w = ∑ i ∈ Finset.range w.length,
      if crossesSlope ((w.take i).foldl slopeNext p) ((w.take (i+1)).foldl slopeNext p)
      then 1 else 0 := by
  induction w generalizing p with
  | nil => simp [countSlope]
  | cons b w ih =>
    rw [List.length_cons, Finset.sum_range_succ', countSlope, ih]
    simp only [List.take_zero, List.take_succ_cons, List.foldl_nil, List.foldl_cons]
    exact add_comm _ _

theorem crossingEnc (w : List Bool) (n : ℕ)
    (h : ∀ i ≤ w.length, ((step^[i]) n < n ↔ (slopeAt w i).1 < (slopeAt w i).2) ∧
      (n < (step^[i]) n ↔ (slopeAt w i).2 < (slopeAt w i).1))
    (htail : ∀ j ≥ w.length, ¬ Crosses n j) :
    {j : ℕ | Crosses n j}.encard = (countSlope (1,1) w : ENat) := by
  classical
  let S := (Finset.range w.length).filter (Crosses n)
  have heq : {j : ℕ | Crosses n j} = (S : Set ℕ) := by
    ext j
    simp only [Finset.mem_coe, Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨lt_of_not_ge (fun hj => htail j hj h), h⟩, And.right⟩
  rw [heq, Set.encard_coe_eq_coe_finsetCard]
  congr 1
  rw [countSlope_eq_sum]
  change ((Finset.range w.length).filter (Crosses n)).card = _
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hi1 := h i hi'.le
  have hi2 := h (i+1) (by omega)
  simp only [Crosses, crossesSlope, hi1.1, hi1.2, hi2.1, hi2.2]
  rfl

end A349325Proof

open OMA.S_oeis_a349325 A349325Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a349325.main := by
  intro k hk
  obtain ⟨w, hw, hdown⟩ := slopeWord (k-1)
  intro hfin
  let M := hfin.toFinset.sup id
  obtain ⟨n, q, hn, hn0, hL, hslope⟩ := realizeBelowAbove w M
  have hb : 2^q < n := by
    rw [← hL]
    exact (hslope _ le_rfl).1.mpr hdown
  have htail : ∀ j ≥ w.length, ¬ Crosses n j := crossings_below hL hb
  have hcard := crossingEnc w n hslope htail
  have hmem : n ∈ {n : ℕ | 0 < n ∧ {j : ℕ | Crosses n j}.encard + 1 = (k : ENat)} := by
    refine ⟨hn0, ?_⟩
    rw [hcard, hw, ← ENat.natCast_one, ← ENat.natCast_add]
    congr 1
    omega
  have hle : n ≤ M := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem)
  exact (not_le_of_gt hn) hle
