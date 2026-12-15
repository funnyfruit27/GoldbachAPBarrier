import ZwsCheckGridMesh

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Grid
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap ZwsAudit.Box
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {f g z : Fin k → ℕ} {D₀ : ℝ}

variable {X₀ : ℝ}


theorem thin (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, 20*Real.log n*((n:ℝ)/(n:ℝ)^t) ≤ (n:ℝ)^(1-t/2) := by
  filter_upwards [Hinge.slow 20 1 (by positivity : 0 < t/2),eventually_ge_atTop 1] with n hl hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [pow_one] at hl
  refine (mul_le_mul_of_nonneg_right hl (show 0 ≤ (n:ℝ)/(n:ℝ)^t by positivity)).trans_eq ?_
  rw [← mul_div_assoc,← Real.rpow_add_one hp.ne',← Real.rpow_sub hp]
  congr 1
  ring

theorem absorb (ht : 0 < t) (hd : t/2 ≤ δ) (hc : c ≤ 8) (hc' : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ((n:ℝ)*(n:ℝ)^(-(t/2))+20*Real.log n*((n:ℝ)/(n:ℝ)^t)) * (sigma n*c) +
        (n:ℝ)^(1-δ) ≤ sigma n * (n:ℝ)^(1-t/4) := by
  filter_upwards [thin ht,powers_enough (by positivity : 0 < t/4) 17,
    eventually_ge_atTop 2] with n hh hl hn ev
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hu := zero_lt_one.trans_le hp
  have hs := sigma_ge hn ev
  have hz := zero_le_one.trans hs
  have h1 : (n:ℝ)*(n:ℝ)^(-(t/2)) = (n:ℝ)^(1-t/2) := by
    rw [mul_comm,← Real.rpow_add_one hu.ne',add_comm,sub_eq_add_neg]
  have h2 := Real.rpow_le_rpow_of_exponent_le hp (sub_le_sub_left hd 1)
  have h3 := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (n:ℝ)^(1-t/2))
  rw [← Real.rpow_add hu,show t/4 + (1-t/2)=1-t/4 by ring] at h3
  rw [h1]
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hz)
    (show 0 ≤ (n:ℝ)^(1-t/2) by positivity)
  have h5 := mul_le_mul_of_nonneg_right hh (mul_nonneg hz hc')
  linarith only [h2,h4,h5,mul_le_mul_of_nonneg_left h3 hz,
    mul_le_mul_of_nonneg_right hs (show 0 ≤ (n:ℝ)^(1-t/2) by positivity)]

#print axioms absorb

end ZwsAudit.Grid
end
