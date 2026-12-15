import ZwsCheckBalanceMain

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def Price (n : ℕ) :=
  ∀ m : ℕ, 1 ≤ m → m ≤ n → (m.totient:ℝ)⁻¹ ≤ (Real.log n)^2 * (m:ℝ)⁻¹

theorem totient_formula (m : ℕ) :
    (m.totient : ℝ) = m * Sieve.base m.primeFactors := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors m)
  simp only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,
    Rat.cast_inv] at h
  exact h

theorem base_monotone (h : m ≤ n) : Sieve.base (head n) ≤ Sieve.base m.primeFactors := by
  have ha : m.primeFactors ⊆ head n := by
    intro p hp
    rw [head,Nat.floor_natCast,Nat.mem_primesLE]
    exact ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
      (Nat.dvd_of_mem_primeFactors hp)).trans h,Nat.prime_of_mem_primeFactors hp⟩
  have hs : ∀ p ∈ head n \ m.primeFactors, p.Prime :=
    fun p hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hh : Sieve.base (head n \ m.primeFactors) ≤ 1 := by
    refine prod_le_one₀ (fun p hp => ?_) (fun p _ => ?_)
    · exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hs p hp).pos))
    · exact sub_le_self _ (by positivity)
  have hx := mul_le_mul_of_nonneg_right hh
    (base_nonnegative (fun p hp => Nat.prime_of_mem_primeFactors (n:=m) hp))
  rw [one_mul,Sieve.base,Sieve.base,prod_sdiff ha] at hx
  exact hx

theorem prices : ∀ᶠ n : ℕ in atTop, Price n := by
  let z := Real.exp (-Real.eulerMascheroniConstant)
  have hz : 0 < z := Real.exp_pos _
  have hlim := mertens_third_theorem_tendsto.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [logNatTop.eventually (eventually_ge_atTop (2/z)),
    hlim.eventually (lt_mem_nhds (show z/2 < z by linarith))] with n hn ht
  have hl : 0 < Real.log n := lt_of_lt_of_le (by positivity) hn
  have hu : z/2 ≤ Real.log n * Sieve.base (head n) := le_of_lt ht
  intro m h1 h2
  have hp : 0 < (m:ℝ) := by exact_mod_cast h1
  have hq : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr h1
  have hx := (div_le_iff₀ hz).mp hn
  have hv : 1 ≤ Real.log n ^ 2 * Sieve.base m.primeFactors := by
    rw [pow_two,mul_assoc]
    exact (show 1 ≤ Real.log n * (z/2) by linarith only [hx]).trans
      (mul_le_mul_of_nonneg_left (hu.trans
        (mul_le_mul_of_nonneg_left (base_monotone h2) hl.le)) hl.le)
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ hq hp,totient_formula m]
  nlinarith only [mul_le_mul_of_nonneg_right hv hp.le]

theorem inverse_sum (_hn : 1 ≤ n) (hu : u ≤ n) :
    ∑ d ∈ Icc 1 u, (d:ℝ)⁻¹ ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
  simp only [Rat.cast_inv,Rat.cast_natCast] at h
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hu)
    (fun _ _ _ => by positivity)).trans h

#print axioms totient_formula
#print axioms base_monotone
#print axioms prices
#print axioms inverse_sum

end ZwsAudit.Balance
end
