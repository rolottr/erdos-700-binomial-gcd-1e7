import Moments
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Bounds

/-! A linear lower bound on the omitted cofactor of a common prefix. -/

namespace Erdos700
open Finset

private theorem factorial_le_product (U : Finset ℕ) (hpos : ∀ p ∈ U, 0 < p) :
    U.card.factorial ≤ ∏ p ∈ U, p := by
  induction U using Finset.strongInductionOn
  · rename_i U ih
    rcases U.eq_empty_or_nonempty with h | h
    · simp [h]
    let p := U.max' h
    have hp : p ∈ U := max'_mem U h
    have hsub : U ⊆ Icc 1 p := fun i hi => mem_Icc.mpr ⟨hpos i hi, le_max' U i hi⟩
    have hcard : U.card ≤ p := by simpa [Nat.card_Icc] using card_le_card hsub
    have hrec := ih (U.erase p) (erase_ssubset hp) (fun i hi => hpos i (mem_of_mem_erase hi))
    have hcount := card_erase_add_one hp
    calc
      _ = (U.erase p).card.factorial * U.card := by
        conv_lhs => rw [← hcount, Nat.factorial_succ]
        rw [mul_comm, hcount]
      _ ≤ (∏ i ∈ U.erase p, i) * p := Nat.mul_le_mul hrec hcard
      _ = _ := prod_erase_mul U (fun i => i) hp

/-- Elementary substitute for an asymptotic estimate of the prime counting function. -/
theorem prime_count_power_bound {x : ℕ} {U : Finset ℕ}
    (hu : ∀ p ∈ U, Nat.Prime p ∧ p ≤ x) : x ^ U.card ≤ 2 ^ (4 * x) := by
  have hc : U.card ≤ x := by
    have hsub : U ⊆ Icc 1 x := fun p hp => mem_Icc.mpr ⟨(hu p hp).1.pos, (hu p hp).2⟩
    simpa [Nat.card_Icc] using card_le_card hsub
  have hp : (∏ p ∈ U, p) ≤ primorial x := by
    have hsub : U ⊆ {p ∈ range (x + 1) | Nat.Prime p} := fun p h =>
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hu p h).2), (hu p h).1⟩
    have hpos : 0 < primorial x := prod_pos fun p h => (mem_filter.mp h).2.pos
    exact Nat.le_of_dvd hpos (prod_dvd_prod_of_subset _ _ (fun i => i) hsub)
  have hfac := (factorial_le_product U fun p h => (hu p h).1.pos).trans
    (hp.trans (primorial_le_four_pow x))
  calc
    _ ≤ (x + 1) ^ U.card := Nat.pow_le_pow_left (Nat.le_succ x) _
    _ ≤ (x + 1).ascFactorial U.card := Nat.pow_succ_le_ascFactorial _ _
    _ = U.card.factorial * (x + U.card).choose U.card := Nat.ascFactorial_eq_factorial_mul_choose _ _
    _ ≤ 4 ^ x * 2 ^ (x + x) := Nat.mul_le_mul hfac
      ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    _ = _ := by
      rw [show 4 = (2 : ℕ) ^ 2 by decide, ← pow_mul, ← pow_add]
      congr 1
      omega

private theorem linear_of_power {n r m : ℕ} {S : Finset ℕ}
    (hs : S ⊆ n.primeFactors) (hm : 0 < m)
    (h : 2 ^ r ≤ (2 * m) ^ ((S.filter (· ≤ 2 * m)).card + 2)) : r ≤ 10 * m := by
  have hm2 : 2 * m ≤ 2 ^ m := by
    clear h
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ]
      omega
  let U := S.filter (· ≤ 2 * m)
  have hu : ∀ p ∈ U, Nat.Prime p ∧ p ≤ 2 * m := by
    intro p hp
    obtain ⟨h, hle⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primeFactors.mp (hs h)).1, hle⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ (2 * m) ^ (U.card + 2) := h
    _ = (2 * m) ^ U.card * (2 * m) ^ 2 := pow_add _ _ _
    _ ≤ 2 ^ (4 * (2 * m)) * (2 ^ m) ^ 2 :=
      Nat.mul_le_mul (prime_count_power_bound hu) (Nat.pow_le_pow_left hm2 _)
    _ = _ := by rw [← pow_mul, ← pow_add, show 4 * (2 * m) + m * 2 = 10 * m by omega]



/-- For varying positive first digits dividing L, the cofactor must be
at least r/(10L) when the prefix ends before the leading digit. -/
theorem linear_unequal_prefix_bound {n r m L : ℕ} {S : Finset ℕ} (a : ℕ → ℕ)
    (hn : 1 < n) (hs : S ⊆ n.primeFactors) (hne : S.Nonempty) (he : n = m * ∏ p ∈ S, p)
    (hL : 0 < L) (ha : ∀ p ∈ S, a p ∣ L) (hsmall : ∀ p ∈ S, a p < p)
    (hproper : ∀ p ∈ S, a p < n / p) (hres : ∀ p ∈ S, n / p ≡ a p [MOD p ^ r]) :
    r ≤ 10 * (L * m) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at he; omega
  exact linear_of_power hs (Nat.mul_pos hL hm)
    (unequal_prefix_length a hn hs hne he hL ha hsmall hproper hres)

/-- For every nonempty selected set of primes, the condition n/p = 1 mod p^r
forces r ≤ 10m, where m is the cofactor outside the selected product. -/
theorem linear_prefix_bound {n r m : ℕ} {S : Finset ℕ} (hn : 1 < n) (hc : ¬ n.Prime)
    (hs : S ⊆ n.primeFactors) (hne : S.Nonempty) (he : n = m * ∏ p ∈ S, p)
    (hres : ∀ p ∈ S, n / p ≡ 1 [MOD p ^ r]) : r ≤ 10 * m := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at he; omega
  exact linear_of_power hs hm (prefix_length hn hc hs hne he hres)

end Erdos700
