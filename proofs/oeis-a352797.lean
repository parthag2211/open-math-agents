import OMAStatements.S_oeis_a352797

namespace A352797Proof

open OMA.S_oeis_a352797

def BeatsPowers (k t : ℕ) : Prop :=
  0 < t ∧ (¬ ∃ e : ℕ, t = 2 ^ e) ∧
    ∀ e : ℕ, 2 ^ e < t → (k * 2 ^ e).divisors.card < (k * t).divisors.card

theorem member_beats_powers {k t : ℕ}
    (h : DivisorRecord k t ∧ ¬ ∃ e : ℕ, t = 2 ^ e) : BeatsPowers k t := by
  exact ⟨h.1.1, h.2, fun e he => h.1.2 _ (by positivity) he⟩

private theorem first_of_least_beats {k t : ℕ}
    (h : IsLeast {r : ℕ | BeatsPowers k r} t) : FirstNonPower k t := by
  have ht : BeatsPowers k t := h.1
  refine ⟨⟨⟨ht.1, ?_⟩, ht.2.1⟩, ?_⟩
  · intro j hj hjt
    by_cases hpow : ∃ e : ℕ, j = 2 ^ e
    · obtain ⟨e, rfl⟩ := hpow
      exact ht.2.2 e hjt
    · by_contra! hdiv
      have hjb : BeatsPowers k j :=
        ⟨hj, hpow, fun e he => (ht.2.2 e (he.trans hjt)).trans_le hdiv⟩
      exact (not_le_of_gt hjt) (h.2 hjb)
  · intro j hj
    exact h.2 (member_beats_powers hj)

theorem beats_has_first {k t : ℕ} (ht : BeatsPowers k t) :
    ∃ r ≤ t, FirstNonPower k r := by
  let S := {r : ℕ | BeatsPowers k r}
  have hS : S.Nonempty := ⟨t, ht⟩
  have hl : IsLeast S (sInf S) :=
    ⟨Nat.sInf_mem hS, fun _ hr => Nat.sInf_le hr⟩
  exact ⟨_, hl.2 ht, first_of_least_beats hl⟩

theorem firstNonPower_iff {k t : ℕ} :
    FirstNonPower k t ↔ IsLeast {r : ℕ | BeatsPowers k r} t := by
  refine ⟨?_, first_of_least_beats⟩
  intro ht
  refine ⟨member_beats_powers ht.1, ?_⟩
  intro j hj
  obtain ⟨r, hrj, hr⟩ := beats_has_first hj
  exact (ht.2 hr.1).trans hrj

end A352797Proof

namespace A352797Proof

theorem splitPrime {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ∃ c : ℕ, 0 < c ∧ p.Coprime c ∧ n = p ^ (n.factorization p) * c :=
  ⟨ordCompl[p] n, Nat.ordCompl_pos p hn.ne', Nat.coprime_ordCompl hp hn.ne',
    (Nat.ordProj_mul_ordCompl_eq_self n p).symm⟩

theorem splitTwo {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : 0 < n) :
    ∃ c : ℕ, 0 < c ∧ p.Coprime c ∧ q.Coprime c ∧
      n = p ^ (n.factorization p) * q ^ (n.factorization q) * c := by
  let a := ordCompl[p] n
  have ha : 0 < a := Nat.ordCompl_pos p hn.ne'
  have hp_a : p.Coprime a := Nat.coprime_ordCompl hp hn.ne'
  have hna : n = p ^ (n.factorization p) * a :=
    (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  obtain ⟨c, hc, hqc, hac⟩ := splitPrime hq ha
  have hq_exp : a.factorization q = n.factorization q := by
    simp [a, Nat.factorization_ordCompl, Finsupp.erase_ne hpq.symm]
  refine ⟨c, hc, hp_a.of_dvd_right ?_, hqc, ?_⟩
  · exact ⟨q ^ a.factorization q, hac.trans (mul_comm _ _)⟩
  · calc
      n = p ^ (n.factorization p) * a := hna
      _ = p ^ (n.factorization p) * (q ^ (a.factorization q) * c) := congrArg _ hac
      _ = _ := by rw [hq_exp, mul_assoc]

end A352797Proof
namespace A352797Proof

open OMA.S_oeis_a352797

private def tau (n : ℕ) : ℕ := n.divisors.card

private theorem tauPrimePow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    tau (p ^ e) = e + 1 := by
  simp [tau, Nat.divisors_prime_pow hp]

private theorem tauPowMul {p c : ℕ} (hp : p.Prime) (hc : p.Coprime c) (e : ℕ) :
    tau (p ^ e * c) = (e + 1) * tau c := by
  change (p ^ e * c).divisors.card = (e + 1) * c.divisors.card
  rw [(hc.pow_left e).card_divisors_mul, ← tau, tauPrimePow hp]

private theorem tauTwo {p q c : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p.Coprime q)
    (hpc : p.Coprime c) (hqc : q.Coprime c) (a b : ℕ) :
    tau (p ^ a * q ^ b * c) = (a + 1) * (b + 1) * tau c := by
  rw [mul_assoc, tauPowMul hp ((hpq.pow_right b).mul_right hpc), tauPowMul hq hqc]
  ac_rfl

private theorem tauPowTimes {p c d : ℕ} (hp : p.Prime) (hc : p.Coprime c)
    (hd : p.Coprime d) (a b : ℕ) :
    tau ((p ^ a * c) * (p ^ b * d)) = (a + b + 1) * tau (c * d) := by
  have heq : (p ^ a * c) * (p ^ b * d) = p ^ (a+b) * (c*d) := by
    rw [pow_add]
    ac_rfl
  rw [heq, tauPowMul hp (hc.mul_right hd)]

private theorem tauTwoTimes {p q c d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p.Coprime q) (hpc : p.Coprime c) (hqc : q.Coprime c)
    (hpd : p.Coprime d) (hqd : q.Coprime d) (a b x y : ℕ) :
    tau ((p ^ a * q ^ b * c) * (p ^ x * q ^ y * d)) =
      (a+x+1) * (b+y+1) * tau (c*d) := by
  have heq : (p ^ a * q ^ b * c) * (p ^ x * q ^ y * d) =
      p ^ (a+x) * q ^ (b+y) * (c*d) := by
    simp only [pow_add]
    ac_rfl
  rw [heq, tauTwo hp hq hpq (hpc.mul_right hpd) (hqc.mul_right hqd)]

private theorem tauTwoWithPowerTwo {p q c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p.Coprime q) (hpc : p.Coprime c) (hqc : q.Coprime c)
    (hp2 : p.Coprime 2) (hq2 : q.Coprime 2) (a b e : ℕ) :
    tau ((p ^ a * q ^ b * c) * 2 ^ e) = (a+1) * (b+1) * tau (c * 2^e) := by
  rw [mul_assoc, tauTwo hp hq hpq (hpc.mul_right (hp2.pow_right e))
    (hqc.mul_right (hq2.pow_right e))]

private theorem swapLt {p q a b c : ℕ} (hp : 0 < p) (hpq : p < q) (hab : a < b)
    (hc : 0 < c) : p^b * q^a * c < p^a * q^b * c := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab.le
  have hd0 : d ≠ 0 := by omega
  have hpow : p ^ d < q ^ d := Nat.pow_lt_pow_left hpq hd0
  have hpos : 0 < p^a * q^a * c := by
    have hq : 0 < q := hp.trans hpq
    positivity
  rw [hd, pow_add, pow_add]
  calc
    p ^ a * p ^ d * q ^ a * c = (p^a * q^a * c) * p^d := by ac_rfl
    _ < (p^a * q^a * c) * q^d := Nat.mul_lt_mul_of_pos_left hpow hpos
    _ = p ^ a * (q ^ a * q ^ d) * c := by ac_rfl

private theorem crossLe {a b x y : ℕ} (hab : a ≤ b) (hyx : y ≤ x) :
    (b+x+1)*(a+y+1) ≤ (a+x+1)*(b+y+1) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hyx
  rw [hd, he]
  have hh : (a+d+(y+e)+1)*(a+y+1) + d*e =
      (a+(y+e)+1)*(a+d+y+1) := by ring
  omega

theorem removeEven {k : ℕ} (hk : 0 < k) (he : Even k) :
    ∃ c : ℕ, 0 < c ∧ c < k ∧ ∀ t, BeatsPowers c t → BeatsPowers k t := by
  obtain ⟨c, hc, h2c, hkc⟩ := splitPrime Nat.prime_two hk
  let A := k.factorization 2
  have hk' : k = 2 ^ A * c := hkc
  have hA : 0 < A := Nat.prime_two.factorization_pos_of_dvd hk.ne' (even_iff_two_dvd.mp he)
  have hAc : (1 : ℕ) < 2 ^ A := (one_lt_pow_iff hA.ne').mpr (by decide)
  have hck : c < k := by
    rw [hk']
    exact lt_mul_of_one_lt_left hc hAc
  refine ⟨c, hc, hck, ?_⟩
  intro t h
  obtain ⟨d, hd, h2d, htd⟩ := splitPrime Nat.prime_two h.1
  let X := t.factorization 2
  have ht' : t = 2 ^ X * d := htd
  have hd1 : 1 < d := by
    by_contra! hle
    have hdeq : d = 1 := by omega
    exact h.2.1 ⟨X, by simpa [hdeq] using ht'⟩
  have hXt : 2 ^ X < t := by
    rw [ht']
    exact lt_mul_of_one_lt_right (by positivity) hd1
  refine ⟨h.1, h.2.1, ?_⟩
  intro e he
  let E := max e X
  have hEX : X ≤ E := le_max_right e X
  have hEe : e ≤ E := le_max_left e X
  have hEt : 2 ^ E < t := by
    rcases le_total e X with hle|hle
    · simpa [E, max_eq_right hle] using hXt
    · simpa [E, max_eq_left hle] using he
  have h1 : tau (c * t) = (X+1) * tau (c*d) := by
    rw [ht']
    have hreg : c * (2 ^ X * d) = 2 ^ X * (c*d) := by ac_rfl
    rw [hreg, tauPowMul Nat.prime_two (h2c.mul_right h2d)]
  have h2 : tau (c * 2 ^ E) = (E+1) * tau c := by
    rw [mul_comm, tauPowMul Nat.prime_two h2c]
  have h3 : (E+1) * tau c < (X+1) * tau (c*d) := by
    have h' := h.2.2 E hEt
    change tau (c * 2 ^ E) < tau (c*t) at h'
    rwa [h1,h2] at h'
  have h4 : tau c < tau (c*d) := by
    by_contra! hle
    exact (not_le_of_gt h3) (Nat.mul_le_mul (by omega) hle)
  have h5 : (A+E+1) * tau c < (A+X+1) * tau (c*d) := calc
    (A+E+1) * tau c = (E+1) * tau c + A * tau c := by ring
    _ < (X+1) * tau (c*d) + A * tau (c*d) :=
      Nat.add_lt_add_of_lt_of_le h3 (Nat.mul_le_mul_left A h4.le)
    _ = (A+X+1) * tau (c*d) := by ring
  change tau (k * 2^e) < tau (k*t)
  have h6 : tau (k * 2^e) = (A+e+1) * tau c := by
    rw [hk']
    have hreg : (2 ^ A * c) * 2 ^ e = 2 ^ (A+e) * c := by
      rw [pow_add]
      ac_rfl
    rw [hreg, tauPowMul Nat.prime_two h2c]
  have h7 : tau (k*t) = (A+X+1) * tau (c*d) := by
    rw [hk',ht',tauPowTimes Nat.prime_two h2c h2d]
  rw [h6,h7]
  exact (Nat.mul_le_mul_right (tau c) (by omega)).trans_lt h5

theorem swapInversion {p q k : ℕ} (hk : 0 < k) (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hpq : p < q) (hinv : k.factorization p < k.factorization q) :
    ∃ c : ℕ, 0 < c ∧ c < k ∧ ∀ t, BeatsPowers c t → ∃ r ≤ t, BeatsPowers k r := by
  obtain ⟨c, hc, hpc, hqc, hkc⟩ := splitTwo hp hq hpq.ne hk
  let A := k.factorization p
  let B := k.factorization q
  have hk' : k = p^A * q^B * c := hkc
  let k' := p^B * q^A * c
  have hk'pos : 0 < k' := by
    have hp0 := hp.pos
    have hq0 := hq.pos
    dsimp [k']
    positivity
  have hk'lt : k' < k := by
    rw [hk']
    exact swapLt hp.pos hpq hinv hc
  have Hpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  have Hp2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have Hq2 : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr (by omega)
  have hbase (e : ℕ) : tau (k * 2 ^ e) = tau (k' * 2 ^ e) := by
    rw [hk']
    dsimp [k']
    rw [tauTwoWithPowerTwo hp hq Hpq hpc hqc Hp2 Hq2,
        tauTwoWithPowerTwo hp hq Hpq hpc hqc Hp2 Hq2]
    ac_rfl
  refine ⟨k', hk'pos, hk'lt, ?_⟩
  intro t ht
  obtain ⟨d, hd, hpd, hqd, htd⟩ := splitTwo hp hq hpq.ne ht.1
  let X := t.factorization p
  let Y := t.factorization q
  have ht' : t = p^X * q^Y * d := htd
  have hsame : tau (k' * t) = (B+X+1) * (A+Y+1) * tau (c*d) := by
    rw [ht']; dsimp [k']
    exact tauTwoTimes hp hq Hpq hpc hqc hpd hqd B A X Y
  by_cases hYX : Y ≤ X
  · refine ⟨t, le_rfl, ht.1, ht.2.1, ?_⟩
    intro e he
    have hkt : tau (k*t) = (A+X+1)*(B+Y+1)*tau (c*d) := by
      rw [hk',ht',tauTwoTimes hp hq Hpq hpc hqc hpd hqd]
    have hmul : tau (k' * t) ≤ tau (k*t) := by
      rw [hsame,hkt]
      exact Nat.mul_le_mul_right _ (crossLe hinv.le hYX)
    change tau (k*2^e) < tau (k*t)
    rw [hbase]
    exact (ht.2.2 e he).trans_le hmul
  · have hXY : X < Y := Nat.lt_of_not_ge hYX
    let r := p^Y * q^X * d
    have hrt : r < t := by
      rw [ht']
      exact swapLt hp.pos hpq hXY hd
    have hrpos : 0 < r := by
      have hp0 := hp.pos
      have hq0 := hq.pos
      dsimp [r]
      positivity
    have hrnot : ¬ ∃ e : ℕ, r = 2^e := by
      have hdvd : p ∣ r :=
        (dvd_pow_self p (by omega : Y ≠ 0)).trans
          ((dvd_mul_right (p^Y) (q^X)).trans (dvd_mul_right (p^Y*q^X) d))
      rintro ⟨e, he⟩
      exact (hp.coprime_iff_not_dvd.mp Hp2) (hp.dvd_of_dvd_pow (he ▸ hdvd))
    refine ⟨r, hrt.le, hrpos, hrnot, ?_⟩
    intro e he
    have hkr : tau (k*r) = tau (k'*t) := by
      rw [hk',hsame]
      dsimp [r]
      rw [tauTwoTimes hp hq Hpq hpc hqc hpd hqd]
      ac_rfl
    change tau (k*2^e) < tau (k*r)
    rw [hkr,hbase]
    exact ht.2.2 e (he.trans hrt)

end A352797Proof
open OMA.S_oeis_a352797 A352797Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a352797.main := by
  intro k h
  obtain ⟨hk, t, ht, hrec⟩ := h
  have hmin (r : ℕ) (hr : BeatsPowers k r) : t ≤ r := (firstNonPower_iff.mp ht).2 hr
  constructor
  · by_contra hodd
    obtain ⟨c, hc, hck, htransfer⟩ := removeEven hk (Nat.not_odd_iff_even.mp hodd)
    obtain ⟨r, hrt, hr⟩ := hrec c hc hck
    have := hmin r (htransfer r ((firstNonPower_iff.mp hr).1))
    omega
  · intro p q hp hq hp2 hpq
    by_contra! hinv
    obtain ⟨c, hc, hck, htransfer⟩ := swapInversion hk hp hq hp2 hpq hinv
    obtain ⟨r, hrt, hr⟩ := hrec c hc hck
    obtain ⟨s, hsr, hs⟩ := htransfer r ((firstNonPower_iff.mp hr).1)
    have := hmin s hs
    omega
