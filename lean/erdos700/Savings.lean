import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact savings for Erdős problem 700(iii). The definitions of f, P and Q
are from FormalConjectures/ErdosProblems/700.lean, blob
3e9483f3a9d36d1331b74005f7dedb3277ca9021, © 2026 The Formal Conjectures
Authors, Apache 2.0. No upstream theorem is imported. -/

namespace Erdos700
open Finset

noncomputable def f (n : ℕ) : ℕ :=
  sInf {m | ∃ k, 1 < k ∧ k ≤ n / 2 ∧ m = Nat.gcd n (n.choose k)}

noncomputable def P (n : ℕ) : ℕ := n.primeFactors.sup id

noncomputable def Q (n : ℕ) : ℕ := n.primeFactors.sup (fun p => p ^ n.factorization p)

def Target : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ¬ n.Prime → 1 < n →
    (f n : ℝ) ≤ C * (n : ℝ) / (Real.log n) ^ A

def saving (n k : ℕ) := n / n.gcd (n.choose k)

def borrows (n k p : ℕ) :=
  #{i ∈ Ico 1 (Nat.log p n + 1) | n % p ^ i < k % p ^ i}

noncomputable def digitSaving (n k : ℕ) :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - borrows n k p)

variable {n k p a : ℕ}

theorem borrow_iff {d : ℕ} (hd : 0 < d) (hk : k ≤ n) :
    n % d < k % d ↔ d ≤ k % d + (n - k) % d := by
  have hm : n % d = (k % d + (n - k) % d) % d := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hk]
  have h₁ := Nat.mod_lt k hd
  have h₂ := Nat.mod_lt (n - k) hd
  by_cases h : d ≤ k % d + (n - k) % d
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show k % d + (n - k) % d - d < d by omega)] at hm
    omega
  · rw [Nat.mod_eq_of_lt (lt_of_not_ge h)] at hm
    omega

theorem choose_valuation (hp : p.Prime) (hk : k ≤ n) :
    (n.choose k).factorization p = borrows n k p := by
  rw [Nat.factorization_choose hp hk (Nat.lt_succ_self _)]
  unfold borrows
  congr 1
  exact filter_congr fun i _ => (borrow_iff (pow_pos hp.pos i) hk).symm

theorem saving_pos (hn : 0 < n) (k : ℕ) : 0 < saving n k :=
  Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hn)

theorem saving_mul_gcd (n k : ℕ) : saving n k * n.gcd (n.choose k) = n :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem saving_val (hn : 0 < n) (hk : k ≤ n) (p : ℕ) :
    (saving n k).factorization p = n.factorization p - (n.choose k).factorization p := by
  rw [saving, Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hn.ne' (Nat.choose_pos hk).ne', Finsupp.tsub_apply,
    Finsupp.inf_apply]
  omega

theorem saving_dvd_index (hk : k ≤ n) (hk0 : k ≠ 0) : saving n k ∣ k := by
  have hn : 0 < n := by omega
  rw [← Nat.factorization_le_iff_dvd (saving_pos hn k).ne' hk0]
  intro p
  rw [saving_val hn hk]
  exact Nat.sub_le_iff_le_add'.mpr (Nat.factorization_le_factorization_choose_add hk hk0)

theorem digitSaving_eq (hn : 0 < n) (hk : k ≤ n) : digitSaving n k = saving n k := by
  have hsub : (saving n k).primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n (n.choose k))) hn.ne'
  calc
    digitSaving n k = ∏ p ∈ n.primeFactors, p ^ (saving n k).factorization p := by
      refine prod_congr rfl fun p hp => ?_
      rw [saving_val hn hk, choose_valuation (Nat.mem_primeFactors.mp hp).1 hk]
    _ = ∏ p ∈ (saving n k).primeFactors, p ^ (saving n k).factorization p := by
      refine (prod_subset hsub ?_).symm
      intro p _ h
      have hz : (saving n k).factorization p = 0 := by
        simpa [← Nat.support_factorization, Finsupp.mem_support_iff] using h
      rw [hz, pow_zero]
    _ = saving n k := (Nat.prod_primeFactors_pow_factorization (saving_pos hn k).ne').symm


/-- For a primary divisor, borrows occur precisely at the extra powers dividing n. -/
theorem borrow_prime_power (hp : p.Prime) (hd : p ^ a ∣ n) (i : ℕ) :
    n % p ^ i < p ^ a % p ^ i ↔ p ^ i ∣ n ∧ ¬ p ^ i ∣ p ^ a := by
  rcases le_or_gt i a with hi | hi
  · have h := pow_dvd_pow p hi
    simp [Nat.mod_eq_zero_of_dvd h, h]
  · have hlt : p ^ a < p ^ i := pow_lt_pow_right₀ hp.one_lt hi
    have hne : ¬ p ^ i ∣ p ^ a := fun h =>
      (Nat.le_of_dvd (pow_pos hp.pos _) h).not_gt hlt
    rw [Nat.mod_eq_of_lt hlt, and_iff_left hne]
    constructor
    · intro h
      have hmul := (Nat.dvd_mod_iff (pow_dvd_pow p hi.le)).mpr hd
      exact Nat.dvd_of_mod_eq_zero (by
        by_contra hn
        exact h.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hmul))
    · intro h
      rw [Nat.mod_eq_zero_of_dvd h]
      exact pow_pos hp.pos _

theorem saving_prime_power (hp : p.Prime) (hn : 0 < n) (hd : p ^ a ∣ n) :
    saving n (p ^ a) = p ^ a := by
  have hk := Nat.le_of_dvd hn hd
  have hk0 := pow_pos hp.pos a
  apply Nat.dvd_antisymm (saving_dvd_index hk hk0.ne')
  rw [hp.pow_dvd_iff_le_factorization (saving_pos hn _).ne', saving_val hn hk,
    choose_valuation hp hk]
  let I := Ico 1 (Nat.log p n + 1)
  have he : borrows n (p ^ a) p =
      #({i ∈ I | p ^ i ∣ n} \ {i ∈ I | p ^ i ∣ p ^ a}) := by
    unfold borrows
    congr 1
    ext i
    simp only [mem_sdiff, mem_filter, borrow_prime_power hp hd, I]
    tauto
  have hsub : {i ∈ I | p ^ i ∣ p ^ a} ⊆ {i ∈ I | p ^ i ∣ n} := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans hd⟩
  have hlog := Nat.lt_pow_succ_log_self hp.one_lt n
  have hcard : #{i ∈ I | p ^ i ∣ p ^ a} = a := by
    rw [← Nat.factorization_eq_card_pow_dvd_of_lt hp hk0 (hk.trans_lt hlog),
      hp.factorization_pow, Finsupp.single_eq_same]
  rw [he, card_sdiff_of_subset hsub, hcard,
    ← Nat.factorization_eq_card_pow_dvd_of_lt hp hn hlog]
  have := (hp.pow_dvd_iff_le_factorization hn.ne').mp hd
  omega

theorem proper_le_half (hd : k ∣ n) (hlt : k < n) : k ≤ n / 2 := by
  obtain ⟨m, hm⟩ := hd
  have hm2 : 2 ≤ m := by
    by_contra! h
    interval_cases m <;> simp_all
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    ((Nat.mul_le_mul_left k hm2).trans_eq hm.symm)

theorem f_mul_primary (hp : p.Prime) (ha : 0 < a) (hd : p ^ a ∣ n) (hlt : p ^ a < n) :
    f n * p ^ a ≤ n := by
  have hf : f n ≤ n.gcd (n.choose (p ^ a)) :=
    Nat.sInf_le ⟨p ^ a, Nat.one_lt_pow ha.ne' hp.one_lt, proper_le_half hd hlt, rfl⟩
  have he := saving_mul_gcd n (p ^ a)
  rw [saving_prime_power hp (by omega) hd, mul_comm] at he
  exact (Nat.mul_le_mul_right _ hf).trans_eq he

theorem f_mul_prime (hn : 1 < n) (hc : ¬ n.Prime) (hp : p.Prime) (hd : p ∣ n) :
    f n * p ≤ n := by
  have hlt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd)
    (fun h => hc (h ▸ hp))
  simpa only [pow_one] using f_mul_primary hp (show 0 < 1 by decide)
    (show p ^ 1 ∣ n by simpa) (show p ^ 1 < n by simpa)

theorem f_sq_mul_power (hn : 1 < n) (hc : ¬ n.Prime) (hp : p.Prime)
    (ha : 0 < a) (hd : p ^ a ∣ n) : f n ^ 2 * p ^ a ≤ n ^ 2 := by
  suffices ∃ k : ℕ, f n * k ≤ n ∧ p ^ a ≤ k ^ 2 by
    obtain ⟨k, hk, hpow⟩ := this
    calc f n ^ 2 * p ^ a ≤ f n ^ 2 * k ^ 2 := Nat.mul_le_mul_left _ hpow
         _ = (f n * k) ^ 2 := (mul_pow _ _ _).symm
         _ ≤ n ^ 2 := Nat.pow_le_pow_left hk _
  rcases (Nat.le_of_dvd (by omega : 0 < n) hd).eq_or_lt with he | hlt
  · have ha2 : 2 ≤ a := by
      by_contra! h
      rw [show a = 1 by omega, pow_one] at he
      exact hc (he ▸ hp)
    have hlt : p ^ (a - 1) < n := by
      rw [← he]
      exact pow_lt_pow_right₀ hp.one_lt (by omega)
    refine ⟨p ^ (a - 1), f_mul_primary hp (by omega)
      ((pow_dvd_pow p (Nat.sub_le a 1)).trans hd) hlt, ?_⟩
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  · refine ⟨p ^ a, f_mul_primary hp ha hd hlt, ?_⟩
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp.pos (by omega)

theorem primeFactors_nonempty (hn : 1 < n) : n.primeFactors.Nonempty := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩⟩

theorem f_mul_P (hn : 1 < n) (hc : ¬ n.Prime) : f n * P n ≤ n := by
  obtain ⟨p, h, he⟩ := exists_mem_eq_sup _ (primeFactors_nonempty hn) id
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
  rw [P, he]
  exact f_mul_prime hn hc hp hd

theorem f_sq_mul_Q (hn : 1 < n) (hc : ¬ n.Prime) : f n ^ 2 * Q n ≤ n ^ 2 := by
  obtain ⟨p, h, he⟩ := exists_mem_eq_sup _ (primeFactors_nonempty hn) (fun p => p ^ n.factorization p)
  obtain ⟨hp, hd, hn0⟩ := Nat.mem_primeFactors.mp h
  rw [Q, he]
  exact f_sq_mul_power hn hc hp
    ((hp.pow_dvd_iff_le_factorization hn0).mp (by simpa using hd : p ^ 1 ∣ n))
    ((hp.pow_dvd_iff_le_factorization hn0).mpr le_rfl)

variable {A C : ℝ}

theorem log_pos (hn : 1 < n) : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)

theorem large_prime (hn : 1 < n) (hc : ¬ n.Prime) (h : Real.log n ^ A ≤ (P n : ℝ)) :
    (f n : ℝ) ≤ n / Real.log n ^ A := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (log_pos hn) A)]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (by exact_mod_cast f_mul_P hn hc)

theorem large_power (hn : 1 < n) (hc : ¬ n.Prime) (h : Real.log n ^ (2 * A) ≤ (Q n : ℝ)) :
    (f n : ℝ) ≤ n / Real.log n ^ A := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (log_pos hn) A)]
  rw [two_mul, Real.rpow_add (log_pos hn), ← sq] at h
  have hs : ((f n : ℝ) * Real.log n ^ A) ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (by exact_mod_cast f_sq_mul_Q hn hc)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

def Residual (A : ℝ) (n : ℕ) : Prop :=
  (P n : ℝ) < Real.log n ^ A ∧ (Q n : ℝ) < Real.log n ^ (2 * A)

theorem residual_many (hn : 1 < n) (h : Residual A n) :
    Real.log n / (2 * A * Real.log (Real.log n)) ≤ (n.primeFactors.card : ℝ) := by
  have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
  have hpos : ∀ p ∈ n.primeFactors, 0 < ((p ^ n.factorization p : ℕ) : ℝ) := by
    intro p hp
    exact_mod_cast pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
  have hb : Real.log n ≤ (n.primeFactors.card : ℝ) * (2 * A * Real.log (Real.log n)) := by
    calc
      Real.log n = ∑ p ∈ n.primeFactors, Real.log ((p ^ n.factorization p : ℕ) : ℝ) :=
        (congrArg Real.log hprod).trans (Real.log_prod fun p hp => (hpos p hp).ne')
      _ ≤ ∑ _p ∈ n.primeFactors, (2 * A * Real.log (Real.log n)) := by
        refine sum_le_sum fun p hp => ?_
        rw [← Real.log_rpow (log_pos hn)]
        have hq : p ^ n.factorization p ≤ Q n := le_sup (f := fun p => p ^ n.factorization p) hp
        exact Real.log_le_log (hpos p hp) ((Nat.cast_le.mpr hq).trans h.2.le)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hden : 0 < 2 * A * Real.log (Real.log n) := by
    by_contra! he
    exact (log_pos hn).not_ge (hb.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) he))
  exact (div_le_iff₀ hden).mpr hb

theorem f_attained (hn : 1 < n) (hc : ¬ n.Prime) :
    ∃ k, 1 < k ∧ k ≤ n / 2 ∧ f n = n.gcd (n.choose k) := by
  obtain ⟨d, hd, hd2, hlt⟩ := Nat.exists_dvd_of_not_prime2 hn hc
  have hne : {m | ∃ k, 1 < k ∧ k ≤ n / 2 ∧ m = Nat.gcd n (n.choose k)}.Nonempty :=
    ⟨_, d, hd2, proper_le_half hd hlt, rfl⟩
  exact Nat.sInf_mem hne

theorem pointwise_iff (hn : 1 < n) (hc : ¬ n.Prime) :
    (f n : ℝ) ≤ C * n / Real.log n ^ A ↔
      ∃ k, 1 < k ∧ k ≤ n / 2 ∧ Real.log n ^ A ≤ C * (digitSaving n k : ℝ) := by
  have hn0 : 0 < n := by omega
  have hiff (k : ℕ) (hk : k ≤ n / 2) :
      (n.gcd (n.choose k) : ℝ) ≤ C * n / Real.log n ^ A ↔
        Real.log n ^ A ≤ C * (digitSaving n k : ℝ) := by
    have hg : 0 < (n.gcd (n.choose k) : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left _ hn0
    have he : (saving n k : ℝ) * n.gcd (n.choose k) = n := by exact_mod_cast saving_mul_gcd n k
    rw [digitSaving_eq hn0 (by omega), le_div_iff₀ (Real.rpow_pos_of_pos (log_pos hn) A)]
    conv_rhs => rw [← mul_le_mul_iff_left₀ hg, mul_assoc, he, mul_comm (Real.log n ^ A)]
  constructor
  · intro h
    obtain ⟨k, hk, hk2, he⟩ := f_attained hn hc
    exact ⟨k, hk, hk2, (hiff k hk2).mp (he ▸ h)⟩
  · rintro ⟨k, hk, hk2, he⟩
    have hf : f n ≤ n.gcd (n.choose k) := Nat.sInf_le ⟨k, hk, hk2, rfl⟩
    exact (Nat.cast_le.mpr hf).trans ((hiff k hk2).mpr he)

/-- The only remaining demand on a smooth input is a single index. At each prime
the contribution counts partial savings, including cases with positive borrow count. -/
def DigitProblem : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ¬ n.Prime → 1 < n → Residual A n →
    ∃ k, 1 < k ∧ k ≤ n / 2 ∧ Real.log n ^ A ≤ C * (digitSaving n k : ℝ)

theorem reduction : Target ↔ DigitProblem := by
  constructor
  · intro h A hA
    obtain ⟨C, hC, h⟩ := h A hA
    exact ⟨C, hC, fun n hc hn _ => (pointwise_iff hn hc).mp (h n hc hn)⟩
  · intro h A hA
    obtain ⟨C, hC, h⟩ := h A hA
    refine ⟨max C 1, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
    intro n hc hn
    have mono {c : ℝ} (hle : c ≤ max C 1) :
        c * n / Real.log n ^ A ≤ max C 1 * n / Real.log n ^ A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
        (Real.rpow_pos_of_pos (log_pos hn) _).le
    by_cases hr : Residual A n
    · exact ((pointwise_iff hn hc).mpr (h n hc hn hr)).trans (mono (le_max_left _ _))
    apply le_trans _ (mono (le_max_right _ _))
    rw [one_mul]
    unfold Residual at hr
    by_cases hp : (P n : ℝ) < Real.log n ^ A
    · exact large_power hn hc (le_of_not_gt fun hq => hr ⟨hp, hq⟩)
    · exact large_prime hn hc (le_of_not_gt hp)

theorem witnesses : (¬ Nat.Prime 4 ∧ 1 < (4 : ℕ)) ∧ f 4 = 2 ∧ P 4 = 2 ∧ Q 4 = 4 ∧
    digitSaving 4 2 = 2 := by
  have hc : ¬ Nat.Prime 4 := by decide
  refine ⟨by decide, ?_, by decide +kernel, by decide +kernel, ?_⟩
  · obtain ⟨k, hk, hk2, he⟩ := f_attained (n := 4) (by decide) hc
    rw [he, show k = 2 by omega]
    decide
  · rw [digitSaving_eq (by decide) (by decide)]
    decide

end Erdos700
