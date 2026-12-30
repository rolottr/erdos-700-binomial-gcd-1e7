import Savings
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Reduction to minimal divisors in a bounded interval, with integral exponents
and no implicit constants. A multiplier may range all the way up to n / (2d). -/

namespace Erdos700
open Finset Filter Asymptotics

variable {n d k p : ℕ} {B : ℝ}

/-- Minimal for divisibility among the divisors of n meeting the threshold. -/
def MinimalDivisor (n : ℕ) (B : ℝ) (d : ℕ) : Prop :=
  d ∣ n ∧ B ≤ (d : ℝ) ∧ (d : ℝ) < B ^ 2 ∧
  ∀ p ∈ d.primeFactors, ((d / p : ℕ) : ℝ) < B

/-- Only bases dividing d impose conditions. -/
def Selects (n d t : ℕ) : Prop :=
  1 < d * t ∧ d * t ≤ n / 2 ∧
  ∀ p ∈ d.primeFactors, borrows n (d * t) p + d.factorization p ≤ n.factorization p

theorem dvd_saving_iff (hn : 0 < n) (hk : k ≤ n) (hd : 0 < d) :
    d ∣ saving n k ↔
      ∀ p ∈ d.primeFactors, borrows n k p + d.factorization p ≤ n.factorization p := by
  rw [← Nat.factorization_le_iff_dvd hd.ne' (saving_pos hn k).ne']
  have mem (p : ℕ) : p ∈ d.primeFactors ↔ d.factorization p ≠ 0 := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  constructor
  · intro h p hp
    have he := h p
    rw [saving_val hn hk, choose_valuation (Nat.mem_primeFactors.mp hp).1 hk] at he
    have := (mem p).mp hp
    omega
  · intro h p
    by_cases hp : p ∈ d.primeFactors
    · rw [saving_val hn hk, choose_valuation (Nat.mem_primeFactors.mp hp).1 hk]
      have := h p hp
      omega
    · have hzero := not_ne_iff.mp (mt (mem p).mpr hp)
      rw [hzero]
      exact Nat.zero_le _

theorem prime_le_Q (hp : p ∈ n.primeFactors) : p ≤ Q n := by
  obtain ⟨hprime, hd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have ha : 1 ≤ n.factorization p := (hprime.pow_dvd_iff_le_factorization hn0).mp (by simpa)
  exact (Nat.le_self_pow (show n.factorization p ≠ 0 by omega) p).trans
    (le_sup (f := fun q => q ^ n.factorization q) hp)

theorem one_lt_threshold (hn : 1 < n) (hQ : (Q n : ℝ) < B) : 1 < B := by
  obtain ⟨p, hp⟩ := primeFactors_nonempty hn
  exact lt_trans (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.trans_le (prime_le_Q hp)) hQ

theorem extract_divisor (hn : 1 < n) (hQ : (Q n : ℝ) < B)
    {s : ℕ} (hs : s ∣ n) (hB : B ≤ (s : ℝ)) :
    ∃ d, d ∣ s ∧ MinimalDivisor n B d := by
  classical
  have hex : ∃ d : ℕ, d ∣ s ∧ B ≤ (d : ℝ) := ⟨s, dvd_refl _, hB⟩
  let d := Nat.find hex
  obtain ⟨hds, hBd⟩ := Nat.find_spec hex
  have hdn : d ∣ n := hds.trans hs
  have hd : 1 < d := by exact_mod_cast (one_lt_threshold hn hQ).trans_le hBd
  have hminimal (p : ℕ) (hp : p ∈ d.primeFactors) : ((d / p : ℕ) : ℝ) < B := by
    obtain ⟨hprime, hpd, hd0⟩ := Nat.mem_primeFactors.mp hp
    exact lt_of_not_ge fun hge =>
      Nat.find_min hex (Nat.div_lt_self (Nat.pos_of_ne_zero hd0) hprime.one_lt)
        ⟨(Nat.div_dvd_of_dvd hpd).trans hds, hge⟩
  refine ⟨d, hds, hdn, hBd, ?_, hminimal⟩
  obtain ⟨p, hp⟩ := primeFactors_nonempty hd
  have hpb : (p : ℝ) < B :=
    (Nat.cast_le.mpr (prime_le_Q (Nat.primeFactors_mono hdn (by omega) hp))).trans_lt hQ
  rw [sq]
  have he : (d : ℝ) = ((d / p : ℕ) : ℝ) * p := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.mem_primeFactors.mp hp).2.1).symm
  rw [he]
  exact mul_lt_mul_of_nonneg_of_pos (hminimal p hp) hpb.le (Nat.cast_nonneg _)
    (lt_trans zero_lt_one (one_lt_threshold hn hQ))

theorem selection_iff (hn : 1 < n) (hc : ¬ n.Prime) (hQ : (Q n : ℝ) < B) :
    (f n : ℝ) ≤ n / B ↔ ∃ d t, MinimalDivisor n B d ∧ Selects n d t := by
  have hB := one_lt_threshold hn hQ
  have hn0 : 0 < n := by omega
  have iff_k (k : ℕ) : (n.gcd (n.choose k) : ℝ) ≤ n / B ↔ B ≤ (saving n k : ℝ) := by
    have hg : 0 < (n.gcd (n.choose k) : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left _ hn0
    have he : (saving n k : ℝ) * n.gcd (n.choose k) = n := by exact_mod_cast saving_mul_gcd n k
    rw [le_div_iff₀ (by linarith : 0 < B), mul_comm]
    conv_rhs => rw [← mul_le_mul_iff_left₀ hg, he]
  constructor
  · intro h
    obtain ⟨k, hk, hk2, he⟩ := f_attained hn hc
    have hs := (iff_k k).mp (he ▸ h)
    obtain ⟨d, hd, hmin⟩ := extract_divisor hn hQ
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n (n.choose k))) hs
    have hd0 := Nat.pos_of_dvd_of_pos hmin.1 hn0
    obtain ⟨t, rfl⟩ := hd.trans (saving_dvd_index (by omega) (by omega))
    exact ⟨d, t, hmin, hk, hk2, (dvd_saving_iff hn0 (by omega) hd0).mp hd⟩
  · rintro ⟨d, t, hmin, h1, h2, hb⟩
    have hd0 := Nat.pos_of_dvd_of_pos hmin.1 hn0
    have hd := (dvd_saving_iff hn0 (by omega : d * t ≤ n) hd0).mpr hb
    have hf : f n ≤ n.gcd (n.choose (d * t)) := Nat.sInf_le ⟨d * t, h1, h2, rfl⟩
    exact (Nat.cast_le.mpr hf).trans ((iff_k _).mpr
      (hmin.2.1.trans (Nat.cast_le.mpr (Nat.le_of_dvd (saving_pos hn0 _) hd))))


/-- If the threshold is at most √n, even a pure prime power fits a single
cutoff on Q. -/
theorem one_power_cutoff (hn : 1 < n) (hc : ¬ n.Prime) (hb : 0 < B)
    (hs : B ^ 2 ≤ (n : ℝ)) (hQ : B ≤ (Q n : ℝ)) : (f n : ℝ) ≤ n / B := by
  rw [le_div_iff₀ hb]
  obtain ⟨p, hp, he⟩ := exists_mem_eq_sup _ (primeFactors_nonempty hn) (fun p => p ^ n.factorization p)
  obtain ⟨hprime, hd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have ha : 1 ≤ n.factorization p := (hprime.pow_dvd_iff_le_factorization hn0).mp (by simpa)
  have heq : Q n = p ^ n.factorization p := he
  have hdvd := (hprime.pow_dvd_iff_le_factorization hn0).mpr (le_refl (n.factorization p))
  rcases (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd).eq_or_lt with h | h
  · have hsq : ((f n : ℝ) * B) ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [mul_pow]
      have hB : B ^ 2 ≤ (Q n : ℝ) := by rwa [heq, h]
      exact (mul_le_mul_of_nonneg_left hB (sq_nonneg _)).trans (by exact_mod_cast f_sq_mul_Q hn hc)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · rw [heq] at hQ
    exact (mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg _)).trans
      (by exact_mod_cast f_mul_primary hprime ha hdvd h)

def SelectionProblem : Prop :=
  ∀ m : ℕ, 0 < m → ∀ᶠ n : ℕ in atTop, ¬ n.Prime → 1 < n →
    (Q n : ℝ) < Real.log n ^ m →
      ∃ d t, MinimalDivisor n (Real.log n ^ m) d ∧ Selects n d t

theorem eventual_cutoff (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, (Real.log n ^ m) ^ 2 ≤ (n : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop ((m * 2 : ℕ) : ℝ) (s := 1) zero_lt_one).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  simp only [Real.norm_eq_abs, Real.rpow_natCast, Real.rpow_one, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
    pow_mul, abs_of_nonneg (sq_nonneg (Real.log n ^ m))] at hn
  exact hn

theorem sharp_reduction : Target ↔ SelectionProblem := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  constructor
  · intro h m hm
    obtain ⟨C, hC, h⟩ := h (m + 1) (by positivity)
    filter_upwards [hlog.eventually_ge_atTop C] with n hnC
    intro hc hn hQ
    apply (selection_iff hn hc hQ).mp
    have hl := log_pos hn
    have hf := h n hc hn
    rw [Real.rpow_add hl, Real.rpow_one, Real.rpow_natCast,
      le_div_iff₀ (by positivity)] at hf
    rw [le_div_iff₀ (by positivity)]
    apply (mul_le_mul_iff_left₀ hl).mp
    rw [mul_assoc]
    exact hf.trans (by rw [mul_comm (n : ℝ)]; exact mul_le_mul_of_nonneg_right hnC (Nat.cast_nonneg _))
  · intro h A hA
    obtain ⟨m, hm⟩ := exists_nat_gt A
    have hm0 : 0 < m := by exact_mod_cast hA.trans hm
    have hevent : ∀ᶠ n : ℕ in atTop, ¬ n.Prime → 1 < n →
        (f n : ℝ) ≤ n / Real.log n ^ A := by
      filter_upwards [h m hm0, eventual_cutoff m, hlog.eventually_ge_atTop 1] with n hs he hl
      intro hc hn
      have hpos := log_pos hn
      have hle : Real.log n ^ A ≤ Real.log n ^ m := by
        simpa using Real.rpow_le_rpow_of_exponent_le hl hm.le
      apply le_trans _ (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hle)
      rcases lt_or_ge (Q n : ℝ) (Real.log n ^ m) with hQ | hQ
      · exact (selection_iff hn hc hQ).mpr (hs hc hn hQ)
      · exact one_power_cutoff hn hc (by positivity) he hQ
    obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
    let C : ℝ := max 1 (Real.log N ^ A)
    have hC : 1 ≤ C := le_max_left _ _
    refine ⟨C, lt_of_lt_of_le zero_lt_one hC, ?_⟩
    intro n hc hn
    have hpos := log_pos hn
    rcases le_or_gt N n with hge | hlt
    · exact (hN n hge hc hn).trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_left (Nat.cast_nonneg _) hC) (by positivity))
    · have hle : Real.log n ^ A ≤ C :=
        (Real.rpow_le_rpow hpos.le (Real.log_le_log (by positivity) (Nat.cast_le.mpr hlt.le)) hA.le).trans
          (le_max_right _ _)
      obtain ⟨k, _, _, he⟩ := f_attained hn hc
      have hf : (f n : ℝ) ≤ n := by
        rw [he]
        exact_mod_cast Nat.le_of_dvd (show 0 < n by omega) (Nat.gcd_dvd_left n (n.choose k))
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul hle hf (Nat.cast_nonneg _) (zero_le_one.trans hC)


/-- The active bases where t fails to save the required exponent. -/
noncomputable def failedBases (n d t : ℕ) :=
  {p ∈ d.primeFactors | n.factorization p < borrows n (d * t) p + d.factorization p}

def Covered (n d : ℕ) : Prop :=
  ∀ t ∈ Icc 1 (n / 2 / d), (failedBases n d t).Nonempty

theorem selects_iff (hd : 1 < d) {t : ℕ} :
    Selects n d t ↔ t ∈ Icc 1 (n / 2 / d) ∧ ¬ (failedBases n d t).Nonempty := by
  rw [mem_Icc, Nat.le_div_iff_mul_le (show 0 < d by omega), mul_comm t]
  have hdt : 1 < d * t ↔ 1 ≤ t := by
    constructor
    · intro h
      by_contra! h0
      simp [show t = 0 by omega] at h
    · exact fun h => hd.trans_le (by simpa using Nat.mul_le_mul_left d h)
  simp only [Selects, hdt, failedBases, Finset.Nonempty, mem_filter, not_exists,
    not_and, not_lt]
  tauto

theorem cover_iff (hn : 1 < n) (hc : ¬ n.Prime) (hQ : (Q n : ℝ) < B) :
    (n : ℝ) / B < f n ↔ ∀ d, MinimalDivisor n B d → Covered n d := by
  rw [← not_le, selection_iff hn hc hQ]
  constructor
  · intro h d hd t ht
    have hd' : 1 < d := by exact_mod_cast (one_lt_threshold hn hQ).trans_le hd.2.1
    by_contra he
    exact h ⟨d, t, hd, (selects_iff hd').mpr ⟨ht, he⟩⟩
  · rintro h ⟨d, t, hd, hs⟩
    have hd' : 1 < d := by exact_mod_cast (one_lt_threshold hn hQ).trans_le hd.2.1
    obtain ⟨ht, he⟩ := (selects_iff hd').mp hs
    exact he (h d hd t ht)

/-- The disproof would require a fixed exponent and an unbounded sequence
of rows on each of which every candidate divisor has a complete cover. -/
theorem disproof_iff : ¬ Target ↔
    ∃ m : ℕ, 0 < m ∧ ∃ᶠ n : ℕ in atTop, ¬ n.Prime ∧ 1 < n ∧
      (Q n : ℝ) < Real.log n ^ m ∧
      ∀ d, MinimalDivisor n (Real.log n ^ m) d → Covered n d := by
  rw [sharp_reduction, SelectionProblem]
  simp only [Filter.Frequently, not_forall, exists_prop]
  apply exists_congr
  intro m
  apply and_congr_right
  intro _
  apply not_congr
  apply eventually_congr
  filter_upwards with n
  by_cases hc : n.Prime
  · simp [hc]
  by_cases hn : 1 < n
  · by_cases hQ : (Q n : ℝ) < Real.log n ^ m
    · simp only [hc, not_false_eq_true, hn, hQ, true_implies, true_and,
        ← selection_iff hn hc hQ, ← cover_iff hn hc hQ, not_lt]
    · simp [hQ]
  · simp [hn]

/-- At each t let j count failing bases among s. The cost j(s+1-j) is
s for one failure or s failures, and at least s for every nonzero j.
Summing gives a second-moment test without an independence assumption. -/
noncomputable def failureCost (n d t : ℕ) : ℕ :=
  (failedBases n d t).card * (d.primeFactors.card + 1 - (failedBases n d t).card)

theorem covered_moment (h : Covered n d) {T : Finset ℕ}
    (hT : T ⊆ Icc 1 (n / 2 / d)) :
    T.card * d.primeFactors.card ≤ ∑ t ∈ T, failureCost n d t := by
  calc
    _ = ∑ _t ∈ T, d.primeFactors.card := by simp
    _ ≤ _ := by
      refine sum_le_sum fun t ht => ?_
      have hpos := Finset.card_pos.mpr (h t (hT ht))
      have hle : (failedBases n d t).card ≤ d.primeFactors.card :=
        card_le_card (filter_subset _ _)
      unfold failureCost
      rw [show d.primeFactors.card + 1 - (failedBases n d t).card =
        d.primeFactors.card - (failedBases n d t).card + 1 by omega, Nat.mul_add, mul_one]
      have hmul' := Nat.mul_le_mul_right (d.primeFactors.card - (failedBases n d t).card)
        (show 1 ≤ (failedBases n d t).card from hpos)
      rw [one_mul] at hmul'
      omega

theorem bound_of_moment (hn : 1 < n) (hc : ¬ n.Prime) (hQ : (Q n : ℝ) < B)
    (hd : MinimalDivisor n B d) {T : Finset ℕ} (hT : T ⊆ Icc 1 (n / 2 / d))
    (h : ∑ t ∈ T, failureCost n d t < T.card * d.primeFactors.card) :
    (f n : ℝ) ≤ n / B :=
  le_of_not_gt fun hbad => h.not_ge (covered_moment ((cover_iff hn hc hQ).mp hbad d hd) hT)

end Erdos700
