import ZwsCheckZeroPower

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def bench (n : ℕ) := expected (n/2) (5*n/8) * sigma n
def target (n : ℕ) := bench n - ((n:ℝ)*threshold n - theta (n/2)^2)/2
def centralForm (n u : ℕ) := centered n (n/2) (5*n/8) u

theorem exact_line (hn : 1 ≤ n) (ev : Even n) (u : ℕ) :
    centralForm n u - target n - (n:ℝ)/2 * (threshold n - centralMass n) =
      error n (n/2) (5*n/8) u := by
  unfold centralForm target bench error
  linarith only [reflected_all hn ev]

theorem critical (g : Global) (j : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ i : ℕ, 400 ≤ i → i ≤ 1022 →
      |centralForm n (power n i) - target n - (n:ℝ)/2 * (threshold n - centralMass n)| ≤
        ε * tol n j := by
  filter_upwards [on_powers g j he,whole_window,eventually_ge_atTop 1] with n hh hw hn
  intro ev i hl hu
  rw [exact_line hn ev]
  exact hh ev (hw ev) i hl hu

theorem escape (g : Global) (j : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ i : ℕ, 400 ≤ i → i ≤ 1022 →
      centralForm n (power n i) < target n - ε * tol n j → threshold n < centralMass n := by
  filter_upwards [critical g j he] with n h
  intro ev i hl hu hx
  refine lt_of_not_ge fun hc => ?_
  linarith only [hx,(abs_le.mp (h ev i hl hu)).1,
    mul_nonneg (by positivity : (0:ℝ) ≤ n/2) (sub_nonneg.mpr hc)]

theorem one_power (g : Global) (j : ℕ) (he : 0 < ε)
    (h : ∀ᶠ n : ℕ in atTop, Even n → Sieve.LocalGRH n → ∃ i : ℕ, 400 ≤ i ∧ i ≤ 1022 ∧
      centralForm n (power n i) < target n - ε * tol n j) : Sieve.Original := by
  apply goal_of_escape
  filter_upwards [escape g j he,h] with n ht hn
  intro ev hg
  obtain ⟨i,hi,hj,hx⟩ := hn ev hg
  exact ht ev i hi hj hx

theorem target_lower (n : ℕ) :
    bench n - (n:ℝ)*sigma n / (180000 * ZwsAudit.k n) ≤ target n := by
  have hk := kp n
  have hs : 0 < sigma n := by rw [sigma_eq]; exact singularSeries_pos n
  have ht : threshold n ≤ sigma n / (90000 * ZwsAudit.k n) := by
    rw [threshold,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right mass_upper (mul_pos hs hk).le, mul_pos hs hk]
  have hm := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
  rw [← mul_div_assoc] at hm
  rw [target,show (n:ℝ)*sigma n / (180000 * ZwsAudit.k n) =
    ((n:ℝ)*sigma n / (90000 * ZwsAudit.k n)) / 2 by ring]
  linarith only [hm,sq_nonneg (theta (n/2))]

#print axioms exact_line
#print axioms critical
#print axioms escape
#print axioms one_power
#print axioms target_lower

end ZwsAudit.Zero
end
