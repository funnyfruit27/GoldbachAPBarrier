import ZwsCheckZeroCritical
import ZwsCheckZeroQuarter

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem sigma_ge (hn : 2 ≤ n) (ev : Even n) : 1 ≤ sigma n := by
  rw [← binary_sigma (by omega : 1 ≤ n) ev]
  exact one_le_goldbachBinarySingularSeries_of_even ev hn

theorem k_upper (hl : 1 ≤ Real.log n) : (ZwsAudit.k n:ℝ) ≤ Real.log n ^ 2 := by
  unfold ZwsAudit.k
  rw [Nat.cast_max,Nat.cast_one]
  exact max_le (one_le_pow₀ hl) (Nat.floor_le (sq_nonneg _))

def cutoff (n : ℕ) := (1 - 1/(19000 * (ZwsAudit.k n:ℝ))) * bench n

theorem cutoff_strict (hn : 72 ≤ n) (ev : Even n) (hl : 1 ≤ Real.log n) :
    cutoff n < target n - (1/4000000) * tol n 2 := by
  have h1 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 := sigma_ge (by omega) ev
  have h3 : 0 < sigma n := by linarith
  have h4 := kp n
  have h5 : 0 < Real.log n := by linarith
  have hm : (n:ℝ) * sigma n ≤ 9 * bench n := by
    rw [bench]
    linarith only [mul_le_mul_of_nonneg_right (mid_width hn) h3.le]
  have hs : (n:ℝ) ≤ n * sigma n := le_mul_of_one_le_right h1.le h2
  have h6 : tol n 2 * (ZwsAudit.k n:ℝ) ≤ n := by
    rw [tol,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (k_upper hl) h1.le
  have h7 : (n:ℝ)*sigma n / (180000 * ZwsAudit.k n) + (1/4000000) * tol n 2 <
      bench n / (19000 * ZwsAudit.k n) := by
    field_simp
    linarith only [hm,h6,hs,h1]
  have he : cutoff n = bench n - bench n / (19000 * ZwsAudit.k n) := by
    unfold cutoff; ring
  linarith only [he,h7,target_lower n]

theorem all_scales (g : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      ∀ i : ℕ, 400 ≤ i → i ≤ 1022 → cutoff n < centralForm n (power n i) := by
  filter_upwards [critical g 2 (by norm_num : (0:ℝ) < 1/4000000),
    eventually_ge_atTop 72,logNatTop.eventually (eventually_ge_atTop 1)] with n hh hn hl
  intro ev hc i hi hj
  have hm := (abs_le.mp (hh ev i hi hj)).1
  linarith only [hm,cutoff_strict hn ev hl,
    mul_nonneg (by positivity : (0:ℝ) ≤ n/2) (sub_nonneg.mpr hc)]

theorem cutoff_original (g : Global)
    (h : ∀ᶠ n : ℕ in atTop, Even n → Sieve.LocalGRH n →
      ∃ i : ℕ, 400 ≤ i ∧ i ≤ 1022 ∧ centralForm n (power n i) ≤ cutoff n) :
    Sieve.Original := by
  apply goal_of_escape
  filter_upwards [h,all_scales g] with n hh ht
  intro ev hg
  obtain ⟨i,hi,hj,hx⟩ := hh ev hg
  exact lt_of_not_ge fun hc => (ht ev hc i hi hj).not_ge hx

#print axioms sigma_ge
#print axioms cutoff_strict
#print axioms all_scales
#print axioms cutoff_original

end ZwsAudit.Zero
end
