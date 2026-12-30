import Savings

/-! A necessary condition for simultaneous small residues of n/p.
The modulus is the product over a chosen subset, with no hypothesis of
independence and no restriction on the other prime factors. -/

namespace Erdos700
open Finset

variable {n r b c W : ℕ} {S : Finset ℕ}

private theorem product_power_dvd {z : ℕ} (hs : S ⊆ n.primeFactors)
    (h : ∀ p ∈ S, p ^ r ∣ z) : (∏ p ∈ S, p) ^ r ∣ z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, mul_pow]
    have hprime := (Nat.mem_primeFactors.mp (hs (mem_insert_self p S))).1
    have hsub : S ⊆ n.primeFactors := (subset_insert _ _).trans hs
    have hcop : p.Coprime (∏ q ∈ S, q) := by
      apply hprime.coprime_iff_not_dvd.mpr
      intro hd
      obtain ⟨q, hq, hd⟩ := (hprime.prime.dvd_finsetProd_iff (fun q => q)).mp hd
      have he := (Nat.prime_dvd_prime_iff_eq hprime (Nat.mem_primeFactors.mp (hsub hq)).1).mp hd
      exact hp (he.symm ▸ hq)
    exact (hcop.pow r r).mul_dvd_of_dvd_of_dvd (h _ (mem_insert_self _ _))
      (ih hsub (fun q hq => h q (mem_insert_of_mem hq)))

/-- Weighted moments allow varying residues. For instance, if n/p is congruent
to a divisor aₚ of L modulo p^r, take w(p) = (L/aₚ)^r and c = L^r. -/
theorem moment_dvd (hs : S ⊆ n.primeFactors) (w : ℕ → ℕ)
    (hres : ∀ p ∈ S, w p * (n / p) ^ r ≡ c [MOD p ^ r])
    (hlo : c ≤ ∑ p ∈ S, w p * (n / p) ^ r) :
    (∏ p ∈ S, p) ^ r ∣ (∑ p ∈ S, w p * (n / p) ^ r) - c := by
  apply product_power_dvd hs
  intro p hp
  apply (Nat.modEq_iff_dvd' hlo).mp
  obtain ⟨hprime, hpn, _⟩ := Nat.mem_primeFactors.mp (hs hp)
  have hz : (∑ q ∈ S.erase p, w q * (n / q) ^ r) ≡ 0 [MOD p ^ r] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    apply dvd_sum
    intro q hq
    obtain ⟨hne, hq⟩ := mem_erase.mp hq
    obtain ⟨hqprime, hqn, _⟩ := Nat.mem_primeFactors.mp (hs hq)
    have hdiv : p ∣ n / q :=
      (Nat.dvd_div_iff_mul_dvd hqn).mpr
        (((Nat.coprime_primes hqprime hprime).mpr hne).mul_dvd_of_dvd_of_dvd hqn hpn)
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdiv r) _
  rw [← sum_erase_add _ _ hp]
  simpa only [zero_add] using (hz.add (hres p hp)).symm

private theorem inverse_square_sum (hs : S ⊆ n.primeFactors) (hn : 1 < n)
    (hb : 2 ≤ b) (hbn : b ≤ n) (hmin : ∀ p ∈ S, b ≤ p) :
    (∑ p ∈ S, 1 / (p : ℝ) ^ 2) < 1 / ((b : ℝ) - 1) := by
  have sub : S ⊆ Ico b (n + 1) := by
    intro p hp
    have hd := (Nat.mem_primeFactors.mp (hs hp)).2.1
    exact mem_Ico.mpr ⟨hmin p hp, Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hd)⟩
  let g (j : ℕ) : ℝ := -(1 / ((j : ℝ) - 1))
  calc
    _ ≤ ∑ p ∈ Ico b (n + 1), 1 / (p : ℝ) ^ 2 :=
       sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ ∑ p ∈ Ico b (n + 1), (g (p + 1) - g p) := by
       refine sum_le_sum fun p hp => ?_
       have hp' : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p from hb.trans (mem_Ico.mp hp).1)
       have h0 : 0 < (p : ℝ) := by linarith
       have h1 : 0 < (p : ℝ) - 1 := by linarith
       simp only [g, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
       field_simp
       nlinarith
    _ = g (n + 1) - g b := sum_Ico_sub g (by omega)
    _ < _ := by
       have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
       simp only [g, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
       linarith [one_div_pos.mpr hn']

private theorem scaled_bound {K : ℕ} (hn : 1 < n) (hs : S ⊆ n.primeFactors)
    (hb : 2 ≤ b) (hmin : ∀ p ∈ S, b ≤ p) (hW : 0 < W)
    (w : ℕ → ℕ) (hw : ∀ p ∈ S, K * (w p * (n / p) ^ r) * p ^ 2 ≤ W * n ^ r)
    (hres : ∀ p ∈ S, w p * (n / p) ^ r ≡ c [MOD p ^ r])
    (hlo : c < ∑ p ∈ S, w p * (n / p) ^ r) :
    (b - 1) * (K * (∏ p ∈ S, p) ^ r) < W * n ^ r := by
  let t (p : ℕ) := w p * (n / p) ^ r
  have hne : S.Nonempty := by
    by_contra! h
    simp [h] at hlo
  obtain ⟨q, hq⟩ := hne
  have hbn := (hmin q hq).trans (Nat.le_of_dvd (show 0 < n by omega)
    (Nat.mem_primeFactors.mp (hs hq)).2.1)
  have hval : (∏ p ∈ S, p) ^ r ≤ ∑ p ∈ S, t p :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hlo) (moment_dvd hs w hres hlo.le)).trans
      (Nat.sub_le _ _)
  have hterm (p : ℕ) (hp : p ∈ S) :
      K * t p * p ^ 2 ≤ W * n ^ r := by
    exact hw p hp
  have hpos : 0 < ((W * n ^ r : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hW (pow_pos (show 0 < n by omega) r)
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hsum : ((K * (∏ p ∈ S, p) ^ r : ℕ) : ℝ) <
      ((W * n ^ r : ℕ) : ℝ) / ((b : ℝ) - 1) := by
    calc
      _ ≤ ((K * (∑ p ∈ S, t p) : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul_left _ hval)
      _ = ∑ p ∈ S, ((K * t p : ℕ) : ℝ) := by rw [mul_sum, Nat.cast_sum]
      _ ≤ ∑ p ∈ S, ((W * n ^ r : ℕ) : ℝ) * (1 / (p : ℝ) ^ 2) := by
        refine sum_le_sum fun p hp => ?_
        have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp (hs hp)).1.pos
        rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
        exact_mod_cast hterm p hp
      _ < _ := by
        rw [← mul_sum, div_eq_mul_one_div]
        exact mul_lt_mul_of_pos_left (inverse_square_sum hs hn hb hbn hmin) hpos
  rw [lt_div_iff₀ (by linarith : 0 < (b : ℝ) - 1), mul_comm,
    ← Nat.cast_one, ← Nat.cast_sub (show 1 ≤ b by omega)] at hsum
  exact_mod_cast hsum

/-- A quantitative obstruction. With weights at most W, primes at least b
and a common weighted residue c strictly below the moment, their product d
satisfies (b-1) b^(r-2) d^r < W n^r. -/
theorem moment_bound (hn : 1 < n) (hs : S ⊆ n.primeFactors)
    (hb : 2 ≤ b) (hmin : ∀ p ∈ S, b ≤ p) (hr : 2 ≤ r)
    (w : ℕ → ℕ) (hw : ∀ p ∈ S, w p ≤ W)
    (hres : ∀ p ∈ S, w p * (n / p) ^ r ≡ c [MOD p ^ r])
    (hlo : c < ∑ p ∈ S, w p * (n / p) ^ r) :
    (b - 1) * (b ^ (r - 2) * (∏ p ∈ S, p) ^ r) < W * n ^ r := by
  let t (p : ℕ) := w p * (n / p) ^ r
  have hW : 0 < W := by
    by_contra! he
    have hz : (∑ p ∈ S, w p * (n / p) ^ r) = 0 := by
      exact sum_eq_zero fun p hp => by rw [Nat.eq_zero_of_le_zero ((hw p hp).trans he), zero_mul]
    omega
  have hterm (p : ℕ) (hp : p ∈ S) :
      b ^ (r - 2) * t p * p ^ 2 ≤ W * n ^ r := by
    have hd := (Nat.mem_primeFactors.mp (hs hp)).2.1
    calc
      _ ≤ p ^ (r - 2) * (W * (n / p) ^ r) * p ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left (hmin p hp) _)
          (Nat.mul_le_mul_right _ (hw p hp)))
      _ = W * ((n / p) ^ r * (p ^ (r - 2) * p ^ 2)) := by ring
      _ = W * n ^ r := by rw [← pow_add, Nat.sub_add_cancel hr, ← mul_pow, Nat.div_mul_cancel hd]
  exact scaled_bound hn hs hb hmin hW w hterm hres hlo

theorem not_all_second_order (hn : 1 < n) (hc : ¬ n.Prime) :
    ∃ p ∈ n.primeFactors, ¬ (n / p) ^ 2 ≡ 1 [MOD p ^ 2] := by
  by_contra! h
  have he : (∏ p ∈ n.primeFactors, p) = n := by
    refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)).symm
    refine prod_congr rfl fun p hp => ?_
    obtain ⟨hprime, hd, hn0⟩ := Nat.mem_primeFactors.mp hp
    have h1 : 1 ≤ n.factorization p :=
      (hprime.pow_dvd_iff_le_factorization hn0).mp (by simpa)
    have h2 : ¬ 2 ≤ n.factorization p := by
      intro hh
      have hh' : p ∣ n / p :=
        (Nat.dvd_div_iff_mul_dvd hd).mpr (by
          rw [← sq]
          exact (hprime.pow_dvd_iff_le_factorization hn0).mpr hh)
      exact hprime.not_dvd_one ((h p hp).dvd_iff (dvd_pow_self p (by decide : 2 ≠ 0)) |>.mp
        (hh'.trans (dvd_pow_self _ (by decide : 2 ≠ 0))))
    rw [show n.factorization p = 1 by omega, pow_one]
  obtain ⟨p, hp⟩ := primeFactors_nonempty hn
  obtain ⟨hprime, hd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hlt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) (fun h => hc (h ▸ hprime))
  have hq : 2 ≤ n / p := by
    rw [Nat.le_div_iff_mul_le hprime.pos, mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (proper_le_half hd hlt)
  have hsum : 1 < ∑ q ∈ n.primeFactors, 1 * (n / q) ^ 2 :=
    lt_of_lt_of_le (b := 1 * (n / p) ^ 2) (by nlinarith)
      (single_le_sum (f := fun q => 1 * (n / q) ^ 2) (by intros; omega) hp)
  have hh := moment_bound hn (Subset.rfl : n.primeFactors ⊆ n.primeFactors)
    (b := 2) le_rfl (fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le) (r := 2)
    le_rfl (fun _ => 1) (W := 1) (fun _ _ => le_rfl) (fun q hq => by
      simpa only [one_mul] using h q hq) hsum
  simp [he] at hh

theorem not_all_cubes (hn : 1 < n) (hc : ¬ n.Prime) :
    ∃ p ∈ n.primeFactors, ¬ n ≡ p [MOD p ^ 3] := by
  obtain ⟨p, hp, hbad⟩ := not_all_second_order hn hc
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨p, hp, fun h => hbad ?_⟩
  have hdiv : n / p ≡ 1 [MOD p ^ 2] := by
    apply Nat.ModEq.mul_left_cancel' hprime.ne_zero
    rw [Nat.mul_div_cancel' hd, mul_one, ← pow_succ']
    exact h
  simpa using hdiv.pow 2


private theorem odd_square_sum (hs : S ⊆ n.primeFactors) (hn : 1 < n) (ho : 2 ∉ S) :
    (∑ p ∈ S, 1 / (p : ℝ) ^ 2) < 1 / 4 := by
  let oddAt (i : ℕ) := 2 * i + 1
  have sub : S ⊆ (Ico 1 (n + 1)).image oddAt := by
    intro p hp
    obtain ⟨hprime, hd, hn0⟩ := Nat.mem_primeFactors.mp (hs hp)
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd
    have h2 := hprime.two_le
    rcases hprime.eq_two_or_odd with he | hi
    · exact (ho (he ▸ hp)).elim
    · exact mem_image.mpr ⟨p / 2, mem_Ico.mpr (by omega), by unfold oddAt; omega⟩
  let g (j : ℕ) : ℝ := -(1 / (4 * j))
  calc
    _ ≤ ∑ p ∈ (Ico 1 (n + 1)).image oddAt, 1 / (p : ℝ) ^ 2 :=
       sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = ∑ i ∈ Ico 1 (n + 1), 1 / (oddAt i : ℝ) ^ 2 := by
       apply sum_image
       intro i _ j _ he
       unfold oddAt at he
       omega
    _ ≤ ∑ i ∈ Ico 1 (n + 1), (g (i + 1) - g i) := by
       refine sum_le_sum fun i hi => ?_
       have hi' : (0 : ℝ) < i := by exact_mod_cast (show 0 < i from (mem_Ico.mp hi).1)
       simp only [g, oddAt, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
       field_simp
       nlinarith
    _ = g (n + 1) - g 1 := sum_Ico_sub g (by omega)
    _ < _ := by
       have hpos : (0 : ℝ) < 1 / (4 * ((n + 1 : ℕ) : ℝ)) := by positivity
       unfold g
       rw [Nat.cast_one, mul_one]
       linarith

/-- The excluded cofactor two case. This uses all odd integers for an upper
bound, so a table of reciprocal prime squares is unnecessary. -/
theorem not_twice_product (hs : S ⊆ n.primeFactors) (hne : S.Nonempty)
    (hres : ∀ p ∈ S, (n / p) ^ 2 ≡ 1 [MOD p ^ 2]) :
    n ≠ 2 * ∏ p ∈ S, p := by
  intro he
  let d := ∏ p ∈ S, p
  have hdvd (p : ℕ) (hp : p ∈ S) : p ∣ d := dvd_prod_of_mem (fun q => q) hp
  obtain ⟨q, hq⟩ := hne
  obtain ⟨hprime, hqn, hn0⟩ := Nat.mem_primeFactors.mp (hs hq)
  have hn : 1 < n := hprime.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqn)
  have hd : 0 < d := by change n = 2 * d at he; omega
  have ho : 2 ∉ S := by
    intro hp
    have h : 2 ∣ n / 2 := by rw [he, Nat.mul_div_cancel_left _ (by decide)]; exact hdvd 2 hp
    have h1 := ((hres 2 hp).dvd_iff (dvd_pow_self 2 (by decide : 2 ≠ 0))).mp
      (h.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
    exact (by decide : ¬ 2 ∣ 1) h1
  have hq2 : 2 ≤ n / q := by
    rw [Nat.le_div_iff_mul_le hprime.pos, he]
    exact Nat.mul_le_mul_left 2 (Nat.le_of_dvd hd (hdvd q hq))
  have hsum : 1 < ∑ p ∈ S, 1 * (n / p) ^ 2 :=
    lt_of_lt_of_le (b := 1 * (n / q) ^ 2) (by nlinarith)
      (single_le_sum (f := fun p => 1 * (n / p) ^ 2) (by intros; omega) hq)
  have hdiv := moment_dvd (r := 2) hs (fun _ => 1) (c := 1)
    (fun p hp => by simpa only [one_mul] using hres p hp) hsum.le
  have hle : d ^ 2 ≤ ∑ p ∈ S, 1 * (n / p) ^ 2 :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hsum) hdiv).trans (Nat.sub_le _ _)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
  have he' : (n : ℝ) = 2 * d := by exact_mod_cast he
  have hlt : (d : ℝ) ^ 2 < (d : ℝ) ^ 2 := by
    calc
      _ ≤ ((∑ p ∈ S, 1 * (n / p) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hle
      _ = (n : ℝ) ^ 2 * (∑ p ∈ S, 1 / (p : ℝ) ^ 2) := by
        rw [Nat.cast_sum, mul_sum]
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp (hs hp)
        rw [one_mul, Nat.cast_pow, Nat.cast_div hpn (by exact_mod_cast hpp.ne_zero),
          div_pow, div_eq_mul_one_div]
      _ < (n : ℝ) ^ 2 * (1 / 4) :=
        mul_lt_mul_of_pos_left (odd_square_sum hs hn ho) (by positivity)
      _ = (d : ℝ) ^ 2 := by rw [he']; ring
  exact lt_irrefl _ hlt


/-- If the short residues divide L, an omitted cofactor or L itself must
be large. The strict comparison is needed to exclude the zero moment gap. -/
theorem divisor_residue_bound {L : ℕ} (hn : 1 < n) (hs : S ⊆ n.primeFactors)
    (hb : 2 ≤ b) (hmin : ∀ p ∈ S, b ≤ p) (hr : 2 ≤ r) (hL : 0 < L)
    (a : ℕ → ℕ) (ha : ∀ p ∈ S, a p ∣ L)
    (hres : ∀ p ∈ S, n / p ≡ a p [MOD p ^ r])
    (hlarge : ∃ p ∈ S, a p < n / p) :
    (b - 1) * (b ^ (r - 2) * (∏ p ∈ S, p) ^ r) < L ^ r * n ^ r := by
  apply moment_bound (c := L ^ r) hn hs hb hmin hr (fun p => (L / a p) ^ r)
  · exact fun p _ => Nat.pow_le_pow_left (Nat.div_le_self _ _) _
  · intro p hp
    rw [← mul_pow]
    have h := (hres p hp).mul_left (L / a p)
    rw [Nat.div_mul_cancel (ha p hp)] at h
    exact h.pow _
  · obtain ⟨p, hp, hlt⟩ := hlarge
    apply lt_of_lt_of_le _ (single_le_sum (f := fun q => (L / a q) ^ r * (n / q) ^ r)
      (by intros; omega) hp)
    rw [← mul_pow]
    have hquot : 0 < L / a p := Nat.div_pos (Nat.le_of_dvd hL (ha p hp))
      (Nat.pos_of_dvd_of_pos (ha p hp) hL)
    apply Nat.pow_lt_pow_left _ (by omega)
    exact lt_of_eq_of_lt (Nat.div_mul_cancel (ha p hp)).symm (Nat.mul_lt_mul_of_pos_left hlt hquot)


/-- Kill exactly the selected small primes with a polynomial, retaining
a common residue at every prime of S. -/
private def vanish (U : Finset ℕ) (x : ℕ) := ∏ q ∈ U, (x - q)

private theorem vanish_le (U : Finset ℕ) (x : ℕ) : vanish U x ≤ x ^ U.card := by
  simpa only [vanish, prod_const] using
    (prod_le_prod (s := U) (f := fun q => x - q) (g := fun _ => x) (fun q _ => Nat.sub_le x q))

private theorem vanish_mod {U : Finset ℕ} {p M : ℕ} (hpn : p ≤ n)
    (h : p ≡ n [MOD M]) (hu : p ∈ U ∨ ∀ q ∈ U, q ≤ p) :
    vanish U p ≡ vanish U n [MOD M] := by
  rcases hu with hp | hb
  · have hzero : vanish U p = 0 := prod_eq_zero hp (Nat.sub_self p)
    rw [hzero]
    apply Nat.ModEq.symm
    rw [Nat.modEq_zero_iff_dvd]
    exact ((Nat.modEq_iff_dvd' hpn).mp h).trans (dvd_prod_of_mem (fun q => n - q) hp)
  · unfold vanish
    induction U using Finset.induction_on with
    | empty => simp [Nat.ModEq.refl]
    | @insert a U ha ih =>
      rw [prod_insert ha, prod_insert ha]
      have hle := hb a (mem_insert_self _ _)
      exact (Nat.ModEq.sub_right hle (hle.trans hpn) h).mul
        (ih fun q hq => hb q (mem_insert_of_mem hq))

private theorem quotient_large (hn : 1 < n) (hc : ¬ n.Prime) {p : ℕ}
    (hp : p ∈ n.primeFactors) (hres : n / p ≡ 1 [MOD p ^ r]) : p ^ r < n / p := by
  obtain ⟨hprime, hd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have hlt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) (fun h => hc (h ▸ hprime))
  have hq : 2 ≤ n / p := by
    rw [Nat.le_div_iff_mul_le hprime.pos, mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (proper_le_half hd hlt)
  have := Nat.le_of_dvd (by omega : 0 < n / p - 1)
    ((Nat.modEq_iff_dvd' (show 1 ≤ n / p by omega)).mp hres.symm)
  omega

/-- A stronger weighted obstruction for varying nonzero digits a(p) < p.
Write x(p) = a(p)p. If the selected prefixes are short and the digits divide L,
remove all x(p) ≤ b using a polynomial in x. The cofactor estimate then pays
only for the number removed and for L. -/
theorem unequal_vanishing_bound {L : ℕ} (a : ℕ → ℕ) (hn : 1 < n) (hs : S ⊆ n.primeFactors)
    (hL : 0 < L) (ha : ∀ p ∈ S, a p ∣ L) (hsmall : ∀ p ∈ S, a p < p)
    (hproper : ∀ p ∈ S, a p < n / p) (hres : ∀ p ∈ S, n / p ≡ a p [MOD p ^ r])
    (hbig : ∃ p ∈ S, b < a p * p)
    (hr : (S.filter (fun p => a p * p ≤ b)).card + 2 ≤ r) :
    b ^ (r - (S.filter (fun p => a p * p ≤ b)).card - 2) * (∏ p ∈ S, p) ^ r <
      L ^ r * n ^ r := by
  let x (p : ℕ) := a p * p
  let T := S.filter (fun p => x p ≤ b)
  let U := T.image x
  let K := b ^ (r - T.card - 2)
  let w (p : ℕ) := (L / a p) ^ r * vanish U (x p)
  have hcnt : U.card ≤ T.card := card_image_le
  have hr' : T.card + 2 ≤ r := hr
  have hub (q : ℕ) (hq : q ∈ U) : q ≤ b := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp hi).2
  have hapos (p : ℕ) (hp : p ∈ S) : 0 < a p := Nat.pos_of_dvd_of_pos (ha p hp) hL
  have hweight (p : ℕ) (hp : p ∈ S) : K * vanish U (x p) * p ^ 2 ≤ x p ^ r := by
    by_cases h : x p ≤ b
    · have hmem : x p ∈ U := mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, h⟩, rfl⟩
      have hzero : vanish U (x p) = 0 := prod_eq_zero hmem (Nat.sub_self _)
      simp [hzero]
    · have hx : 0 < x p := by omega
      have hpx : p ≤ x p := Nat.le_mul_of_pos_left _ (hapos p hp)
      calc
        _ ≤ x p ^ (r - T.card - 2) * x p ^ T.card * x p ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : b ≤ x p) _)
            ((vanish_le U (x p)).trans (Nat.pow_le_pow_right hx hcnt))) (Nat.pow_le_pow_left hpx _)
        _ = _ := by
          rw [← pow_add, ← pow_add, show r - T.card - 2 + T.card + 2 = r by omega]
  have hw (p : ℕ) (hp : p ∈ S) : K * (w p * (n / p) ^ r) * p ^ 2 ≤ L ^ r * n ^ r := by
    have hd := (Nat.mem_primeFactors.mp (hs hp)).2.1
    calc
      _ = (L / a p) ^ r * (K * vanish U (x p) * p ^ 2) * (n / p) ^ r := by unfold w; ring
      _ ≤ (L / a p) ^ r * x p ^ r * (n / p) ^ r :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hweight p hp))
      _ = _ := by
        unfold x
        rw [← mul_pow, ← mul_pow, ← mul_assoc, Nat.div_mul_cancel (ha p hp), mul_assoc,
          Nat.mul_div_cancel' hd, mul_pow]
  have hcommon (p : ℕ) (hp : p ∈ S) : w p * (n / p) ^ r ≡ L ^ r * vanish U n [MOD p ^ r] := by
    have hd := (Nat.mem_primeFactors.mp (hs hp)).2.1
    have he := (hres p hp).mul_right p
    rw [Nat.div_mul_cancel hd] at he
    have hxn : x p ≤ n :=
      (Nat.mul_le_mul_right p (hproper p hp).le).trans_eq (Nat.div_mul_cancel hd)
    have hu : x p ∈ U ∨ ∀ q ∈ U, q ≤ x p := by
      by_cases h : x p ≤ b
      · exact Or.inl (mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, h⟩, rfl⟩)
      · exact Or.inr fun q hq => (hub q hq).trans (le_of_not_ge h)
    have heq := (hres p hp).mul_left (L / a p)
    rw [Nat.div_mul_cancel (ha p hp)] at heq
    unfold w
    rw [mul_right_comm, ← mul_pow]
    exact (heq.pow r).mul (vanish_mod hxn he.symm hu)
  obtain ⟨p, hp, hpb⟩ := hbig
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp (hs hp)
  have hpos : 0 < vanish U (x p) := prod_pos fun q hq => Nat.sub_pos_of_lt ((hub q hq).trans_lt hpb)
  have hquot : p ^ r < n / p := by
    have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt (hproper p hp))
      ((Nat.modEq_iff_dvd' (hproper p hp).le).mp (hres p hp).symm)
    exact hh.trans_lt (Nat.sub_lt ((hapos p hp).trans (hproper p hp)) (hapos p hp))
  have hq : 0 < n / p := by omega
  have hgap : a p ^ r * n ^ T.card < (n / p) ^ r := by
    calc
      _ = a p ^ r * p ^ T.card * (n / p) ^ T.card := by
        rw [mul_assoc, ← mul_pow, Nat.mul_div_cancel' hd]
      _ < (n / p) * (n / p) * (n / p) ^ T.card :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt
          ((Nat.pow_le_pow_left (hsmall p hp).le _).trans_lt hquot)
          ((Nat.pow_le_pow_right hprime.pos (by omega : T.card ≤ r)).trans_lt hquot)) (pow_pos hq _)
      _ ≤ (n / p) ^ r := by
        rw [← sq, ← pow_add]
        exact Nat.pow_le_pow_right hq (by omega)
  have hLq := Nat.div_pos (Nat.le_of_dvd hL (ha p hp)) (hapos p hp)
  have hlo : L ^ r * vanish U n < ∑ q ∈ S, w q * (n / q) ^ r := by
    calc
      _ ≤ L ^ r * n ^ T.card :=
        Nat.mul_le_mul_left _ ((vanish_le U n).trans (Nat.pow_le_pow_right (by omega) hcnt))
      _ = (L / a p) ^ r * (a p ^ r * n ^ T.card) := by
        rw [← mul_assoc, ← mul_pow, Nat.div_mul_cancel (ha p hp)]
      _ < (L / a p) ^ r * (n / p) ^ r := Nat.mul_lt_mul_of_pos_left hgap (pow_pos hLq _)
      _ ≤ w p * (n / p) ^ r := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hpos)
      _ ≤ _ := single_le_sum (f := fun q => w q * (n / q) ^ r) (by intros; omega) hp
  simpa only [show 2 - 1 = (1 : ℕ) by decide, one_mul] using
    scaled_bound hn hs (b := 2) le_rfl (fun q hq => (Nat.mem_primeFactors.mp (hs hq)).1.two_le)
      (pow_pos hL r) w hw hcommon hlo

theorem vanishing_bound (hn : 1 < n) (hc : ¬ n.Prime) (hs : S ⊆ n.primeFactors)
    (hres : ∀ p ∈ S, n / p ≡ 1 [MOD p ^ r])
    (hbig : ∃ p ∈ S, b < p) (hr : (S.filter (· ≤ b)).card + 2 ≤ r) :
    b ^ (r - (S.filter (· ≤ b)).card - 2) * (∏ p ∈ S, p) ^ r < n ^ r := by
  have hproper (p : ℕ) (hp : p ∈ S) : 1 < n / p :=
    (Nat.one_le_pow _ _ (Nat.mem_primeFactors.mp (hs hp)).1.pos).trans_lt
      (quotient_large hn hc (hs hp) (hres p hp))
  simpa only [one_mul, one_pow] using unequal_vanishing_bound (L := 1) (b := b) (fun _ => 1)
    hn hs zero_lt_one (fun _ _ => dvd_refl _) (fun p hp => (Nat.mem_primeFactors.mp (hs hp)).1.one_lt)
    hproper hres (by simpa only [one_mul]) (by simpa only [one_mul])

/-- A common denominator for unequal first digits enters multiplicatively
in the bound on the length of the following zero run. -/
theorem unequal_prefix_length {m L : ℕ} (a : ℕ → ℕ) (hn : 1 < n)
    (hs : S ⊆ n.primeFactors) (hne : S.Nonempty) (he : n = m * ∏ p ∈ S, p)
    (hL : 0 < L) (ha : ∀ p ∈ S, a p ∣ L) (hsmall : ∀ p ∈ S, a p < p)
    (hproper : ∀ p ∈ S, a p < n / p) (hres : ∀ p ∈ S, n / p ≡ a p [MOD p ^ r]) :
    2 ^ r ≤ (2 * (L * m)) ^ ((S.filter (· ≤ 2 * (L * m))).card + 2) := by
  let d := ∏ p ∈ S, p
  let z := L * m
  let u := (S.filter (· ≤ 2 * z)).card
  have hm : 0 < m := Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at he; omega
  have hz : 0 < z := Nat.mul_pos hL hm
  change 2 ^ r ≤ (2 * z) ^ (u + 2)
  have hmz : m ≤ z := Nat.le_mul_of_pos_left _ hL
  have hz2 : 2 ≤ 2 * z := by omega
  have hpx (p : ℕ) (hp : p ∈ S) : p ≤ a p * p :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_dvd_of_pos (ha p hp) hL)
  by_cases hr : u + 2 ≤ r
  · by_cases hbig : ∃ p ∈ S, 2 * z < p
    · have hcnt : (S.filter (fun p => a p * p ≤ 2 * z)).card ≤ u := by
        apply card_le_card
        intro p hp
        obtain ⟨hp, hle⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hp, (hpx p hp).trans hle⟩
      obtain ⟨p, hp, hpb⟩ := hbig
      have hlt : (2 * z) ^ (r - u - 2) * d ^ r < L ^ r * n ^ r := by
        apply lt_of_le_of_lt _
          (unequal_vanishing_bound (b := 2 * z) a hn hs hL ha hsmall hproper hres
            ⟨p, hp, hpb.trans_le (hpx p hp)⟩ (by omega))
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
      rw [← mul_pow, he, ← mul_assoc L m, mul_pow (L * m)] at hlt
      have h : (2 * z) ^ (r - u - 2) < z ^ r := Nat.lt_of_mul_lt_mul_right hlt
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hz r)
      rw [← mul_pow]
      calc
        (2 * z) ^ r = (2 * z) ^ (u + 2) * (2 * z) ^ (r - u - 2) := by
          rw [← pow_add, show u + 2 + (r - u - 2) = r by omega]
        _ ≤ _ := Nat.mul_le_mul_left _ h.le
    · push Not at hbig
      obtain ⟨p, hp⟩ := hne
      have hprime := (Nat.mem_primeFactors.mp (hs hp)).1
      have hu : u = S.card := by
        unfold u
        rw [filter_eq_self.mpr hbig]
      have hprod : d ≤ (2 * z) ^ u := by
        rw [hu, ← prod_const]
        exact prod_le_prod hbig
      have hq := Nat.le_of_dvd (Nat.sub_pos_of_lt (hproper p hp))
        ((Nat.modEq_iff_dvd' (hproper p hp).le).mp (hres p hp).symm)
      calc
        2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hprime.two_le _
        _ ≤ n / p := hq.trans (Nat.sub_le _ _)
        _ ≤ n := Nat.div_le_self _ _
        _ = m * d := he
        _ ≤ (2 * z) ^ 2 * (2 * z) ^ u :=
          Nat.mul_le_mul ((show m ≤ 2 * z by omega).trans
            (Nat.le_self_pow (by decide : 2 ≠ 0) _)) hprod
        _ = (2 * z) ^ (u + 2) := by rw [mul_comm, ← pow_add]
  · exact (Nat.pow_le_pow_left hz2 r).trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- If the omitted cofactor is m, the common run of zero digits after
digit 1 has bounded length. Only the selected primes ≤ 2m affect the exponent. -/
theorem prefix_length {m : ℕ} (hn : 1 < n) (hc : ¬ n.Prime)
    (hs : S ⊆ n.primeFactors) (hne : S.Nonempty) (he : n = m * ∏ p ∈ S, p)
    (hres : ∀ p ∈ S, n / p ≡ 1 [MOD p ^ r]) :
    2 ^ r ≤ (2 * m) ^ ((S.filter (· ≤ 2 * m)).card + 2) := by
  have hproper (p : ℕ) (hp : p ∈ S) : 1 < n / p :=
    (Nat.one_le_pow _ _ (Nat.mem_primeFactors.mp (hs hp)).1.pos).trans_lt
      (quotient_large hn hc (hs hp) (hres p hp))
  simpa only [one_mul] using unequal_prefix_length (L := 1) (fun _ => 1) hn hs hne he
    zero_lt_one (fun _ _ => dvd_refl _) (fun p hp => (Nat.mem_primeFactors.mp (hs hp)).1.one_lt)
    hproper hres

end Erdos700
