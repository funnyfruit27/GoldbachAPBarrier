import ZwsCheckCapAllRows

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

theorem short_range (n : ℕ) (x t : ℝ) : ((factorsAt n t x).card:ℝ) ≤ (n:ℝ)^x := by
  have hh : (factorsAt n t x) ⊆ Icc 1 (level n x) :=
    fun p hp => mem_Icc.mpr ⟨(in_factors.mp hp).1.pos,Nat.le_floor (in_factors.mp hp).2.2.1⟩
  have ht := card_le_card hh
  rw [Nat.card_Icc,Nat.add_sub_cancel] at ht
  exact (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))

theorem cost_nonneg (n : ℕ) (U : Finset ℕ) (y : ℝ) (hk : 0 ≤ K) :
    0 ≤ remCost n U y K := by
  unfold remCost errors expense apErr
  positivity

theorem charge (hn : 1 ≤ n) (hx : x ≤ 1) (U : Finset ℕ) (hk : 0 ≤ K) (y t : ℝ) :
    (∑ r ∈ factorsAt n t x, Real.log r * remCost n U y K) ≤
      ((2:ℝ)^U.card*K*Real.log n^5) * (n:ℝ)^(x+2*y+1/2) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_nonneg hn1
  have he := cost_nonneg n U y hk
  have hc := sum_le_card_nsmul (factorsAt n t x) (fun r : ℕ => Real.log r * remCost n U y K) (Real.log n * remCost n U y K)
    (fun r hr => mul_le_mul_of_nonneg_right (Real.log_le_log
      (by exact_mod_cast (in_factors.mp hr).1.pos : (0:ℝ)<r)
      ((in_factors.mp hr).2.2.1.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hx))) he)
  rw [nsmul_eq_mul] at hc
  refine (hc.trans (mul_le_mul_of_nonneg_right (short_range n x t) (mul_nonneg hl he))).trans ?_
  have hz : (level n y:ℝ) ≤ (n:ℝ)^y := Nat.floor_le (by positivity)
  rw [remCost,errors,expense,apErr,Real.rpow_add hn',Real.rpow_add hn',
    two_mul y,Real.rpow_add hn',← Real.sqrt_eq_rpow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hz 2)
    (by positivity : 0 ≤ (2:ℝ)^U.card * Real.log n^2 * (K*(Real.sqrt n * Real.log n^2))))
    hl) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem charge_small (U : Finset ℕ) (hk : 0 ≤ K) (hx : x ≤ 1)
    (hy : x+2*y < 1/2) (he : 0 < ε) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, Even n →
    (∑ r ∈ factorsAt n t x, Real.log r * remCost n U y K) ≤ ε * bench n := by
  let c := (2:ℝ)^U.card*K
  filter_upwards [Hinge.slow (9*c/ε) 5
    (show 0 < 1-(x+2*y+1/2) by linarith),eventually_ge_atTop 72] with n hs hn ev
  refine (charge (by omega : 1 ≤ n) hx U hk y t).trans ?_
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (n:ℝ)^(x+2*y+1/2))
  rw [← Real.rpow_add hn',sub_add_cancel,Real.rpow_one,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ he] at ht
  unfold c at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (Hinge.size_budget hn ev) he.le]

#print axioms charge_small

end ZwsAudit.Cap
end
