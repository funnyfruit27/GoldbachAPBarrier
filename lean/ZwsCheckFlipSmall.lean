import ZwsCheckFlipLoss
import ZwsCheckFlipRange

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

theorem charged (U : Finset ℕ) (hk : 0 ≤ K) (hx : x ≤ 1/2)
    (ha : 4*α+x < 1) (he : 0 < ε) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ factorsAt n t x,
      amount n U K α r * (Real.log n * r) ≤ ε * bench n := by
  let β := 2*α+(1+x)/2
  let C : ℝ := 2^U.card*(1+2*K)
  have hb : 0 < 1-β := by unfold β;linarith
  filter_upwards [Hinge.slow (9*C/ε) 5 hb,eventually_ge_atTop 72,
    logNatTop.eventually (eventually_ge_atTop 1)] with n hs hn hl ev r hr
  have hn' : 1 ≤ n := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn'
  have ht := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (n:ℝ)^β)
  rw [← Real.rpow_add hn0,sub_add_cancel,Real.rpow_one,div_mul_eq_mul_div,
    div_mul_eq_mul_div,div_le_iff₀ he] at ht
  have hx' := (in_factors.mp hr).2.2.1
  have hu : r ≤ n := by
    have hr' : (r:ℝ) ≤ n := hx'.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hn' : 1 ≤ (n:ℝ)) (show x ≤ 1 by linarith))
    exact_mod_cast hr'
  have h := fee hn' hl (in_factors.mp hr).1.pos hu hx' hk U α
  unfold β C at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (Hinge.size_budget hn ev) he.le,
    mul_le_mul_of_nonneg_right h (zero_le_one.trans hl)]

#print axioms charged

end ZwsAudit.Flip
end
