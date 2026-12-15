import ZwsCheckCapLoss

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Anchor
open ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

theorem charge_row (hn : 1 ≤ n) (hr : (r:ℝ) ≤ (n:ℝ)^x)
    (U : Finset ℕ) (hk : 0 ≤ K) (y : ℝ) :
    (r:ℝ) * (Real.log n * remCost n U y K) ≤
      ((2:ℝ)^U.card*K*Real.log n^5) * (n:ℝ)^(x+2*y+1/2) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_nonneg hn1
  have he := cost_nonneg n U y hk
  refine (mul_le_mul_of_nonneg_right hr (mul_nonneg hl he)).trans ?_
  have hz : (level n y:ℝ) ≤ (n:ℝ)^y := Nat.floor_le (by positivity)
  rw [remCost,errors,expense,apErr,Real.rpow_add hn',Real.rpow_add hn',
    two_mul y,Real.rpow_add hn',← Real.sqrt_eq_rpow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hz 2)
    (by positivity : 0 ≤ (2:ℝ)^U.card * Real.log n^2 * (K*(Real.sqrt n * Real.log n^2))))
    hl) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem charge_uniform (U : Finset ℕ) (hk : 0 ≤ K)
    (hy : x+2*y < 1/2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r : ℕ, (r:ℝ) ≤ (n:ℝ)^x →
    (r:ℝ) * (Real.log n * remCost n U y K) ≤ ε * bench n := by
  let c := (2:ℝ)^U.card*K
  filter_upwards [Hinge.slow (9*c/ε) 5
    (show 0 < 1-(x+2*y+1/2) by linarith),eventually_ge_atTop 72] with n hs hn ev r hr
  refine (charge_row (by omega : 1 ≤ n) hr U hk y).trans ?_
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (n:ℝ)^(x+2*y+1/2))
  rw [← Real.rpow_add hn',sub_add_cancel,Real.rpow_one,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_iff₀ he] at ht
  unfold c at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (Hinge.size_budget hn ev) he.le]

#print axioms charge_uniform

end ZwsAudit.Anchor
end
