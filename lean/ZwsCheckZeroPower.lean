import ZwsCheckZeroUniform

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def power (n i : ℕ) := gauge n ^ i

theorem powers :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, 400 ≤ i → i ≤ 1022 →
      family n (power n i) (gauge n) := by
  filter_upwards [eventually_restricted,log_below 1 1] with n hz hl
  rw [one_mul,pow_one] at hl
  intro i hi hj
  have hs : (gauge n:ℝ)^2048 ≤ Real.sqrt n := by
    have hh := pow_le_pow_left₀ (by positivity) (root_small n) 2
    rwa [← pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _)] at hh
  unfold family power
  rw [Nat.cast_pow]
  refine ⟨hz.large,le_rfl,pow_le_pow_right₀ hz.large hi,?_⟩
  have hx := pow_le_pow_left₀ (Real.log_natCast_nonneg _) hl 3
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
    (Nat.cast_nonneg _)).trans ?_
  rw [← pow_mul,← pow_add,← pow_succ]
  exact (pow_le_pow_right₀ hz.large (by omega : i*2+3+1 ≤ 2048)).trans hs

theorem precision (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Upper n a b →
      ∀ i : ℕ, 400 ≤ i → i ≤ 1022 →
      |error n a b (power n i)| ≤ C * ((n:ℝ)/gauge n) := by
  obtain ⟨C,hC,h⟩ := uniform g
  refine ⟨C,hC,?_⟩
  filter_upwards [h,powers] with n hn hu
  intro ev a b hw i hi hj
  exact hn ev hw (hu i hi hj)

theorem power_saving (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Upper n a b →
      ∀ i : ℕ, 400 ≤ i → i ≤ 1022 →
      |error n a b (power n i)| ≤ C * (n:ℝ)^(1-1/4096:ℝ) := by
  obtain ⟨C,hC,h⟩ := precision g
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,gauge_cover,eventually_ge_atTop 1] with n hn hh hp
  intro ev a b hw i hi hj
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  rw [slow,← Real.rpow_natCast ((n:ℝ)^(1/8192:ℝ)) 2,← Real.rpow_mul hx.le,
    show (1/8192:ℝ)*(↑(2:ℕ):ℝ) = 1/4096 by norm_num] at hh
  have hg : 0 < (gauge n:ℝ) := by
    have : 0 < (n:ℝ)^(1/4096:ℝ) := by positivity
    linarith only [hh,this]
  refine (hn ev hw i hi hj).trans ?_
  rw [Real.rpow_sub hx,Real.rpow_one,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ hg (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C * n)]

theorem on_powers (g : Global) (j : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Upper n a b →
      ∀ i : ℕ, 400 ≤ i → i ≤ 1022 → |error n a b (power n i)| ≤ ε * tol n j := by
  obtain ⟨C,hC,h⟩ := precision g
  filter_upwards [h,log_below j (C/ε),eventually_restricted] with n hn hh hz
  intro ev a b hw i hi hj
  have hh' : C * Real.log n ^ j ≤ ε * gauge n := by
    rw [div_mul_eq_mul_div,div_le_iff₀ he] at hh
    rwa [mul_comm ε]
  have hp : 0 < (gauge n:ℝ) := zero_lt_one.trans_le hz.large
  have hl : 0 < Real.log n := by linarith [hw.1.high]
  refine (hn ev hw i hi hj).trans ?_
  rw [tol,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh' (Nat.cast_nonneg n)]

#print axioms powers
#print axioms precision
#print axioms power_saving
#print axioms on_powers

end ZwsAudit.Zero
end
