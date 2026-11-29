import OMAStatements.S_oeis_a246073

/-!
Every permutation with two n-cycles qualifies, giving a lower bound.
At prime indices, the only cycles meeting the restricted half have length one
or n. The cases outside the two-cycle family have an exponentially negligible
normalized count. Stirling's formula gives the common liminf 2 / sqrt(pi).
-/

namespace OMA.S_oeis_a246073

open Equiv Equiv.Perm
open scoped Nat

noncomputable def twos (n : ℕ) : Finset (Perm (Fin (2 * n))) := by
  classical
  exact Finset.univ.filter (fun g => g.cycleType = (Multiset.replicate 2 n))

theorem twoCycleNat (n : ℕ) (hn : 2 ≤ n) :
    (twos n).card * (2 * n ^ 2) = (2 * n)! := by
  classical
  have h := card_of_cycleType_mul_eq (Fin (2 * n)) (Multiset.replicate 2 n)
  have he : n + n = 2 * n := by omega
  simpa [twos, hn, he, pow_two, mul_assoc, mul_left_comm, mul_comm] using h

theorem lowNat (n : ℕ) : (twos n).card ≤ a n := by
  classical
  apply Finset.card_le_card
  intro σ hσ
  have ht : σ.cycleType = Multiset.replicate 2 n := (Finset.mem_filter.mp hσ).2
  have hord : orderOf σ ∣ n := by
    rw [← lcm_cycleType, Multiset.lcm_dvd]
    simp [ht]
  have hp := orderOf_dvd_iff_pow_eq_one.mp hord
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i _ => by simp [hp]⟩

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem cycleLenOfFixedPow {σ : Perm α} {p : ℕ} (hp : p.Prime) {x : α}
    (hx : σ x ≠ x) (hpow : (σ^p) x = x) :
    (σ.cycleOf x).support.card = p := by
  have hmod := (zpow_eq_zpow_on_iff σ (x := x) (m := (p : ℤ)) (n := 0) hx).mp
    (by simpa using hpow)
  have hd' : ((σ.cycleOf x).support.card : ℤ) ∣ (p : ℤ) :=
    Int.dvd_iff_emod_eq_zero.mpr (by simpa using hmod)
  have hd : (σ.cycleOf x).support.card ∣ p := by exact_mod_cast hd'
  exact (hp.eq_one_or_self_of_dvd _ hd).resolve_left
    (by have := (isCycle_cycleOf σ hx).two_le_card_support; omega)

theorem extRestrict (σ : Perm α) (S : Finset α) (hs : σ.support ≤ S) :
    ofSubtype (σ.subtypePerm (isInvariant_of_support_le hs)) = σ :=
  (ofSubtype_eq_iff (isInvariant_of_support_le hs)).2 ⟨hs, fun _ => rfl⟩

theorem residual_le {σ c : Perm α} (hc : c ∈ σ.cycleFactorsFinset) {U : Finset α}
    (hfix : ∀ x, x ∉ U → x ∉ c.support → σ x = x) :
    (σ*c⁻¹).support ≤ U \ c.support := by
  intro x hx
  have hx' : x ∉ c.support := fun h => (Finset.disjoint_left.mp
    (disjoint_mul_inv_of_mem_cycleFactorsFinset hc).disjoint_support hx h).elim
  refine Finset.mem_sdiff.mpr ⟨?_, hx'⟩
  by_contra hu
  apply (mem_support.mp hx)
  have hinv : c⁻¹ x = x := notMem_support.mp (by rwa [support_inv])
  rw [Perm.mul_apply, hinv, hfix x hu hx']

theorem cycleTypeTwoOfDisjoint {σ c d : Perm α} {p : ℕ}
    (hc : c ∈ σ.cycleFactorsFinset) (hd : d ∈ σ.cycleFactorsFinset)
    (hcd : c ≠ d) (hpc : c.support.card = p) (hpd : d.support.card = p)
    (hα : Fintype.card α = 2*p) :
    σ.cycleType = Multiset.replicate 2 p := by
  classical
  have H := σ.cycleFactorsFinset_pairwise_disjoint hc hd hcd
  have hc' := (mem_cycleFactorsFinset_iff.mp hc)
  have hd' := (mem_cycleFactorsFinset_iff.mp hd)
  have hs : c.support ∪ d.support = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint H.disjoint_support, hpc, hpd, hα]
    omega
  have hd_eq : σ = c*d := by
    ext x
    have hx : x ∈ c.support ∪ d.support := by rw [hs]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [Perm.mul_apply, notMem_support.mp (fun z =>
        Finset.disjoint_left.mp H.disjoint_support hx z), hc'.2 x hx]
    · rw [Perm.mul_apply, notMem_support.mp (fun z =>
        Finset.disjoint_left.mp H.disjoint_support z (apply_mem_support.mpr hx)), hd'.2 x hx]
  rw [hd_eq, H.cycleType_mul, hc'.1.cycleType, hd'.1.cycleType, hpc, hpd]
  rfl

theorem primeOneCycle {σ : Perm α} {p : ℕ} (hp : p.Prime) (U : Finset α)
    (hα : Fintype.card α = 2*p)
    (hpow : ∀ x, x ∉ U → (σ^p) x = x) :
    σ.cycleType = Multiset.replicate 2 p ∨ σ.support ≤ U ∨
      ∃ c : Perm α, c.support.card = p ∧ (σ*c⁻¹).support ≤ U \ c.support := by
  classical
  by_cases htwo : σ.cycleType = Multiset.replicate 2 p
  · exact Or.inl htwo
  right
  by_cases hsub : σ.support ≤ U
  · exact Or.inl hsub
  right
  obtain ⟨x,hx,hUx⟩ : ∃ x, x ∈ σ.support ∧ x ∉ U := by
    simpa [Finset.subset_iff] using hsub
  let c := σ.cycleOf x
  have hc : c ∈ σ.cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr hx
  have hpc : c.support.card = p := cycleLenOfFixedPow hp (mem_support.mp hx) (hpow _ hUx)
  refine ⟨c, hpc, residual_le hc ?_⟩
  intro y hUy hy
  by_contra hn
  let d := σ.cycleOf y
  have hd : d ∈ σ.cycleFactorsFinset :=
    cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hn)
  have hpd : d.support.card = p := cycleLenOfFixedPow hp hn (hpow _ hUy)
  have hcd : c ≠ d := fun h =>
    hy ((eq_cycleOf_of_mem_cycleFactorsFinset_iff σ c hc y).mp h)
  exact htwo (cycleTypeTwoOfDisjoint hc hd hcd hpc hpd hα)

open scoped Finset
noncomputable def allOn (S : Finset α) : Finset (Perm α) :=
  Finset.univ.image (fun σ : Perm S => ofSubtype σ)

theorem allOn_card (S : Finset α) : (allOn S).card ≤ S.card ! := by
  unfold allOn
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_perm]

theorem mem_allOn {σ : Perm α} {S : Finset α} (hs : σ.support ≤ S) :
    σ ∈ allOn S := by
  refine Finset.mem_image.mpr ⟨σ.subtypePerm (isInvariant_of_support_le hs), Finset.mem_univ _, ?_⟩
  exact extRestrict σ S hs

noncomputable def combineOn (S R : Finset α) : Finset (Perm α) :=
  ((allOn R) ×ˢ (allOn S)).image (fun x => x.1 * x.2)

theorem combineOn_card (S R : Finset α) :
    (combineOn S R).card ≤ R.card ! * S.card ! := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul (allOn_card _) (allOn_card _)

noncomputable def oneCode (U : Finset α) (p : ℕ) : Finset (Perm α) :=
  U.powerset.biUnion (fun W =>
    ((Uᶜ).powersetCard (p - W.card)).biUnion (fun B =>
      combineOn (W ∪ B) (U \ W)))

theorem oneCode_mem {σ c : Perm α} {p : ℕ} (U : Finset α)
    (hc : c.support.card = p) (hr : (σ*c⁻¹).support ≤ U \ c.support) :
    σ ∈ oneCode U p := by
  let W := c.support ∩ U
  let B := c.support \ U
  have hs : W ∪ B = c.support := by
    ext x
    simp only [W, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hW : W ⊆ U := Finset.inter_subset_right
  have hB : B ⊆ Uᶜ := by
    intro x hx
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  have hdis : Disjoint W B := by
    rw [Finset.disjoint_left]
    intro x hx hh
    exact (Finset.mem_compl.mp (hB hh)) (hW hx)
  have hbcard : B.card = p - W.card := by
    have := Finset.card_union_of_disjoint hdis
    rw [hs, hc] at this
    omega
  have hr' : (σ*c⁻¹).support ≤ U \ W := by
    intro x hx
    have hh := Finset.mem_sdiff.mp (hr hx)
    exact Finset.mem_sdiff.mpr ⟨hh.1, fun h => hh.2 (Finset.mem_inter.mp h).1⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨W, Finset.mem_powerset.mpr hW, Finset.mem_biUnion.mpr ?_⟩
  refine ⟨B, Finset.mem_powersetCard.mpr ⟨hB, hbcard⟩, Finset.mem_image.mpr ?_⟩
  refine ⟨(σ*c⁻¹,c), Finset.mem_product.mpr ⟨mem_allOn hr', mem_allOn (by rw [hs])⟩, ?_⟩
  simp

theorem oneCode_card (U : Finset α) (p : ℕ)
    (hU : U.card = p) (hV : (Uᶜ).card = p) :
    (oneCode U p).card ≤ 2^p * (p ! * p !) := by
  unfold oneCode
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ W ∈ U.powerset, p ! * p ! := Finset.sum_le_sum (fun W hW => by
      have hWU := Finset.mem_powerset.mp hW
      have hWp : W.card ≤ p := hU ▸ Finset.card_le_card hWU
      let d := p - W.card
      have hdp : d ≤ p := Nat.sub_le _ _
      have hR : (U \ W).card = d := by rw [Finset.card_sdiff_of_subset hWU, hU]
      refine Finset.card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _ ∈ (Uᶜ).powersetCard d, d ! * p ! := Finset.sum_le_sum (fun B hB => by
          obtain ⟨hBV, hb⟩ := Finset.mem_powersetCard.mp hB
          have hdis : Disjoint W B := by
            rw [Finset.disjoint_left]
            intro x hx hh
            exact (Finset.mem_compl.mp (hBV hh)) (hWU hx)
          have hS : (W ∪ B).card = p := by
            rw [Finset.card_union_of_disjoint hdis, hb]
            dsimp [d]
            omega
          exact (combineOn_card _ _).trans_eq (by rw [hR, hS]))
        _ = p.choose d * d ! * p ! := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hV, mul_assoc]
          rfl
        _ ≤ p ! * p ! := by
          apply Nat.mul_le_mul_right
          have h := Nat.choose_mul_factorial_mul_factorial hdp
          calc
            _ ≤ (p.choose d * d !) * (p-d)! := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
            _ = _ := h)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, hU]; rfl

theorem upperNat (p : ℕ) (hp : p.Prime) :
    a p ≤ (twos p).card + p ! + 2^p * (p ! * p !) := by
  classical
  let l : Fin p ↪ Fin (2*p) := Fin.castLEEmb (by omega)
  let V : Finset (Fin (2*p)) := Finset.univ.map l
  let U : Finset (Fin (2*p)) := Vᶜ
  have hV : V.card = p := by simp [V]
  have hU : U.card = p := by
    simp only [U, Finset.card_compl, Fintype.card_fin, hV]
    omega
  have hVu : (Uᶜ).card = p := by simpa [U] using hV
  have h : a p ≤ ((twos p ∪ allOn U) ∪ oneCode U p).card := by
    apply Finset.card_le_card
    intro σ hσ
    obtain ⟨_, hσ⟩ := Finset.mem_filter.mp hσ
    have hpow (x : Fin (2*p)) (hx : x ∉ U) : (σ^p) x = x := by
      have hmem : x ∈ V := by simpa [U] using hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hmem
      exact hσ _ i.isLt
    rcases primeOneCycle hp U (Fintype.card_fin _) hpow with ht | hs | ⟨c,hc,hr⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_allOn hs))
    · exact Finset.mem_union_right _ (oneCode_mem U hc hr)
  calc
    _ ≤ _ := h
    _ ≤ ((twos p ∪ allOn U).card) + (oneCode U p).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (by simpa [hU] using allOn_card U) _))
      (oneCode_card U p hU hVu)

end OMA.S_oeis_a246073
open Filter
open scoped Topology

namespace PermLimitWork

noncomputable def denom (n : ℕ) : ℝ :=
  (Nat.factorial (n - 1) : ℝ)^2 * 4^(n - 1) / Real.sqrt n

noncomputable def mainCount (n : ℕ) : ℝ :=
  (Nat.factorial (2 * n) : ℝ) / (2 * (n : ℝ)^2)

noncomputable def errorCount (n : ℕ) : ℝ :=
  (Nat.factorial n : ℝ) + 2^n * (Nat.factorial n : ℝ)^2

private theorem factorSucc {n : ℕ} (hn : 1 ≤ n) :
    (Nat.factorial n : ℝ) = (n : ℝ) * (Nat.factorial (n - 1) : ℝ) := by
  have h : n - 1 + 1 = n := by omega
  have hw := Nat.factorial_succ (n - 1)
  rw [h] at hw
  exact_mod_cast hw

private theorem powSucc {n : ℕ} (hn : 1 ≤ n) :
    (4 : ℝ)^n = (4 : ℝ)^(n - 1) * 4 := by
  rw [← pow_succ, Nat.sub_add_cancel hn]

private theorem sqrtBound {n : ℕ} (hn : 1 ≤ n) : Real.sqrt (n : ℝ) ≤ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (0 : ℝ) ≤ n := by positivity
  have hh : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  apply (sq_le_sq₀ hh hne).mp
  rw [Real.sq_sqrt hne]
  nlinarith

private theorem mainEq {n : ℕ} (hn : 1 ≤ n) :
    mainCount n / denom n = 2 * (Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  have hs0 : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos _).ne'
  have hf : (Nat.factorial (n - 1) : ℝ) ≠ 0 := by positivity
  have ha : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hb : Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
    push_cast
    rw [show (2 : ℝ) * (2 * (n : ℝ)) = 4 * (n : ℝ) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs4]
  have hc : ((((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n)) =
      (4 : ℝ)^n * (((n : ℝ) / Real.exp 1)^n)^2 := by
    push_cast
    rw [show (2 * (n : ℝ)) / Real.exp 1 = 2 * ((n : ℝ) / Real.exp 1) by ring,
      mul_pow, pow_mul, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    ring
  have hd : (((n : ℝ) * (Nat.factorial (n - 1) : ℝ)) /
      (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1)^n))^2 =
      ((n : ℝ)^2 * (Nat.factorial (n - 1) : ℝ)^2) /
        ((2 * (n : ℝ)) * (((n : ℝ) / Real.exp 1)^n) ^ 2) := by
    rw [div_pow, mul_pow, mul_pow, ha]
  unfold mainCount denom
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq, hb, hc, factorSucc hn, powSucc hn, hd]
  field_simp
  rw [Real.sq_sqrt hn'.le]
  ring

private theorem mainLimit :
    Tendsto (fun n : ℕ => mainCount n / denom n) atTop (𝓝 (2 / Real.sqrt Real.pi)) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have ht : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    exact ⟨b, fun n hn => by omega⟩
  have hne : Real.sqrt Real.pi ≠ 0 := by positivity
  have hl := tendsto_const_nhds (x := (2:ℝ)) |>.mul
    ((hs.comp ht).div (hs.pow 2) (pow_ne_zero _ hne))
  have hc : (2:ℝ) * (Real.sqrt Real.pi / Real.sqrt Real.pi ^ 2) = 2 / Real.sqrt Real.pi := by
    field_simp
  rw [hc] at hl
  exact hl.congr' <| (eventually_ge_atTop (1:ℕ)).mono fun n h => (mainEq h).symm

private theorem errorBound {n : ℕ} (hn : 1 ≤ n) :
    errorCount n / denom n ≤ 8 * ((n : ℝ)^3 * (1 / 2 : ℝ)^n) := by
  have hb : (0 : ℝ) < denom n := by unfold denom; positivity
  have hs : Real.sqrt (n : ℝ) ≤ n := sqrtBound hn
  have hf : (1 : ℝ) ≤ Nat.factorial n := by exact_mod_cast (Nat.factorial_pos n)
  have hp : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have hh : (Nat.factorial n : ℝ) ≤ 2^n * (Nat.factorial n : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (Nat.factorial n : ℝ))]
  have h1 : errorCount n ≤ 2 * (2:ℝ)^n * (Nat.factorial n : ℝ)^2 := by
    unfold errorCount
    nlinarith
  calc
    errorCount n / denom n ≤ (2 * 2^n * (Nat.factorial n : ℝ)^2) / denom n :=
      div_le_div_of_nonneg_right h1 hb.le
    _ = 8 * ((n : ℝ)^2 * Real.sqrt n * (1/2:ℝ)^n) := by
      unfold denom
      have hz : (2:ℝ)^n ≠ 0 := by positivity
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hf0 : (Nat.factorial (n - 1) : ℝ) ≠ 0 := by positivity
      have hsq : (4 : ℝ)^n = (2 : ℝ)^n * (2 : ℝ)^n := by rw [← mul_pow]; norm_num
      have hpow : (4 : ℝ)^(n - 1) * 4 = (2:ℝ)^n * (2:ℝ)^n := (powSucc hn).symm.trans hsq
      have hp' : (4 : ℝ)^(n - 1) = ((2 : ℝ)^n)^2 / 4 := by
        apply (eq_div_iff (by norm_num : (4:ℝ) ≠ 0)).mpr
        simpa only [pow_two] using hpow
      rw [factorSucc hn, one_div_pow, hp']
      field_simp
      ring
    _ ≤ _ := by
      have hg := mul_le_mul_of_nonneg_left hs (sq_nonneg (n:ℝ))
      have hq : (0:ℝ) ≤ (1/2:ℝ)^n := by positivity
      have hu := mul_le_mul_of_nonneg_right hg hq
      nlinarith

private theorem errorLimit : Tendsto (fun n : ℕ => errorCount n / denom n) atTop (𝓝 0) := by
  have h0 : ∀ᶠ n : ℕ in atTop, (0:ℝ) ≤ errorCount n / denom n :=
    Filter.Eventually.of_forall fun n => by unfold errorCount denom; positivity
  have hsmall := tendsto_const_nhds (x := (8:ℝ)) |>.mul
    (tendsto_pow_const_mul_const_pow_of_lt_one 3 (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ) < 1 by norm_num))
  rw [mul_zero] at hsmall
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall h0
    ((eventually_ge_atTop (1:ℕ)).mono fun _ hn => errorBound hn)

private theorem limitBounds :
    (1.128 : ℝ) ≤ 2 / Real.sqrt Real.pi ∧ 2 / Real.sqrt Real.pi < 1.129 := by
  have hp0 : 0 < Real.sqrt Real.pi := by positivity
  have hπ := Real.sq_sqrt Real.pi_pos.le
  constructor
  · apply (le_div_iff₀ hp0).mpr
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, hπ]
    nlinarith [Real.pi_lt_d4]
  · apply (div_lt_iff₀ hp0).mpr
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, hπ]
    nlinarith [Real.pi_gt_d4]

theorem fromCounts (a : ℕ → ℕ)
    (lower : ∀ n : ℕ, 2 ≤ n → mainCount n ≤ (a n : ℝ))
    (upper : ∀ n : ℕ, n.Prime → (a n : ℝ) ≤ mainCount n + errorCount n) :
    ∃ L : ℝ, 1.128 ≤ L ∧ L < 1.129 ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, L - ε < (a n : ℝ) / denom n) ∧
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, (a n : ℝ) / denom n < L + ε) := by
  let L := (2:ℝ) / Real.sqrt Real.pi
  refine ⟨L, limitBounds.1, limitBounds.2, ?_, ?_⟩
  · intro ε hε
    have hEv : ∀ᶠ n : ℕ in atTop, L - ε < mainCount n / denom n :=
      mainLimit.eventually (Ioi_mem_nhds (show L - ε < L by linarith))
    filter_upwards [hEv, eventually_ge_atTop (2:ℕ)] with n hh hn
    have hden : 0 ≤ denom n := by unfold denom; positivity
    exact hh.trans_le (div_le_div_of_nonneg_right (lower n hn) hden)
  · intro ε hε
    have hU := mainLimit.add errorLimit
    rw [add_zero] at hU
    have hEv : ∀ᶠ n : ℕ in atTop, mainCount n / denom n + errorCount n / denom n < L + ε :=
      hU.eventually (Iio_mem_nhds (show L < L + ε by linarith))
    rw [eventually_atTop] at hEv
    rw [frequently_atTop]
    intro n
    obtain ⟨N, hN⟩ := hEv
    obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max n N)
    refine ⟨p, (le_max_left _ _).trans hpN, ?_⟩
    have hden : 0 ≤ denom p := by unfold denom; positivity
    have hb := div_le_div_of_nonneg_right (upper p hp) hden
    rw [add_div] at hb
    exact hb.trans_lt (hN p ((le_max_right _ _).trans hpN))

end PermLimitWork
namespace PermLimitWork

open OMA.S_oeis_a246073
open scoped Nat

private theorem twos_eq_mainCount (n : ℕ) (hn : 2 ≤ n) :
    (twos n).card = mainCount n := by
  unfold mainCount
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  apply (eq_div_iff (by positivity : (2 * (n : ℝ)^2) ≠ 0)).mpr
  exact_mod_cast twoCycleNat n hn

private theorem exactOfUpper
    (hiNat : ∀ n : ℕ, n.Prime →
      a n ≤ (twos n).card + (n ! + 2 ^ n * (n !)^2)) :
    (type_of% @OMA.S_oeis_a246073.main) := by
  apply fromCounts (a := a)
  · intro n hn
    rw [← twos_eq_mainCount n hn]
    exact_mod_cast lowNat n
  · intro n hn
    rw [← twos_eq_mainCount n hn.two_le]
    unfold errorCount
    exact_mod_cast hiNat n hn

end PermLimitWork
theorem OMA.solution : type_of% @OMA.S_oeis_a246073.main := by
  apply PermLimitWork.exactOfUpper
  intro n hn
  simpa [pow_two, Nat.add_assoc] using OMA.S_oeis_a246073.upperNat n hn
