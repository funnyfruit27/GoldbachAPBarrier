import ZwsCheckTest
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz
import Mathlib

noncomputable section
open SpectralChen Finset Filter
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Sieve
/- Kept in this small dependency closure to avoid combining two independent
copies of the same upstream large-prime-gaps declarations. -/

theorem logNatTop : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

variable {N X m n p q j r A M J Y : ℕ} {t x y : ℝ}

variable {S : Finset ℕ}

/- Only product identities for prime divisors and counting their multiples
are needed. The cutoff can be an arbitrary real number. -/

theorem log_factors (n : ℕ) :
    ∑ p ∈ n.primeFactors, Real.log p = Real.log (∏ p ∈ n.primeFactors, p : ℕ) := by
  rw [Nat.cast_prod,Real.log_prod]
  exact fun i hi => by exact_mod_cast (Nat.prime_of_mem_primeFactors hi).ne_zero

theorem log_dvd (u : 1 ≤ n) (h : S ⊆ n.primeFactors) :
    ∑ p ∈ S, Real.log p ≤ Real.log n := by
  refine (sum_le_sum_of_subset_of_nonneg h
    (fun p _ _ => Real.log_natCast_nonneg p)).trans ?_
  rw [log_factors]
  refine Real.log_le_log ?_ (by exact_mod_cast (Nat.le_of_dvd u (Nat.prod_primeFactors_dvd n)))
  exact_mod_cast prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

theorem harmonic_primes (u : 1 ≤ Y) (h : ∀ p ∈ S, Nat.Prime p ∧ p ≤ Y) :
    ∑ p ∈ S, Real.log p / p ≤ 2*Real.log Y := by
  have a₀ : 0 < (Y:ℝ) := by exact_mod_cast u
  have each (p : ℕ) (v : p ∈ S) : (Y:ℝ) * (Real.log p / p) ≤
      2 * (∑ i ∈ range Y, if p∣i+1 then Real.log p else 0) := by
    have z := h p v
    have h₀ : 1 ≤ Y/p := Nat.div_pos z.2 z.1.pos
    have g : Y ≤ 2*(Y/p)*p := by
      have j := Nat.lt_div_mul_add (a:=Y) z.1.pos
      nlinarith [Nat.mul_le_mul_right p h₀]
    have u₁ : 0 < (p:ℝ) := by exact_mod_cast z.1.pos
    rw [←sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ u₁]
    have y := mul_le_mul_of_nonneg_right
      (show (Y:ℝ) ≤ 2*(↑(Y/p:ℕ):ℝ)*p by exact_mod_cast g) (Real.log_natCast_nonneg p)
    linarith only [y]
  have row (i : ℕ) (v : i ∈ range Y) :
      (∑ p ∈ S, if p∣i+1 then Real.log p else 0) ≤ Real.log Y := by
    rw [← sum_filter]
    have b : S.filter (fun p => p∣i+1) ⊆ (i+1).primeFactors := by
      intro p t
      have q := mem_filter.mp t
      exact Nat.mem_primeFactors.mpr ⟨(h p q.1).1,q.2,by omega⟩
    exact (log_dvd (by omega) b).trans (Real.log_le_log
      (by exact_mod_cast Nat.succ_pos i) (by exact_mod_cast (show i+1≤Y from mem_range.mp v)))
  apply le_of_mul_le_mul_left _ a₀
  rw [mul_sum]
  refine (sum_le_sum each).trans ?_
  rw [←mul_sum,sum_comm]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum row)
    (by norm_num : (0:ℝ)≤2)).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul];ring)

theorem prime_head (v : 1 ≤ y) (h : ∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ y) :
    ∑ p ∈ S, Real.log p / p ≤ 2*Real.log y := by
  have z : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using v)
  refine (harmonic_primes z (fun p t => ⟨(h p t).1,Nat.le_floor (h p t).2⟩)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by exact_mod_cast z) (Nat.floor_le (zero_le_one.trans v))) (by norm_num)

theorem prime_tail (v : 1 ≤ Real.log n) (u : 1≤n)
    (h : ∀ p ∈ S, p.Prime ∧ p ∣ n ∧ Real.log n < p) :
    ∑ p ∈ S, Real.log p / p ≤ 1 := by
  have a₀ := zero_lt_one.trans_le v
  have s : S ⊆ n.primeFactors := by
    intro i t
    exact Nat.mem_primeFactors.mpr ⟨(h i t).1,(h i t).2.1,by omega⟩
  calc
    _ ≤ ∑ p ∈ S, Real.log p / Real.log n := sum_le_sum fun p t =>
      div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) a₀ (h p t).2.2.le
    _ ≤ _ := by rw [← Finset.sum_div,div_le_one a₀]; exact log_dvd u s

#print axioms harmonic_primes
#print axioms prime_tail

end ZwsAudit.Sieve
end
