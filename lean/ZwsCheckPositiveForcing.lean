import ZwsCheckPositiveRoot

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def actualRow (n r : ℕ) := link n (n/2) (5*n/8) (long n) r
def predicted (n r : ℕ) := ideal n (n/2) (5*n/8) (long n) r
def gainOff (n : ℕ) := ∑ r ∈ slopes n, (actualRow n r - predicted n r)
def actualOff (n : ℕ) := ∑ r ∈ slopes n, actualRow n r

theorem bench_lower (hn : 72 ≤ n) (ev : Even n) :
    (n:ℝ)/9 ≤ bench n := by
  refine (mid_width hn).trans (le_mul_of_one_le_right ?_ (sigma_ge (by omega) ev))
  exact le_trans (by positivity) (mid_width hn)

theorem bench_positive (hn : 72 ≤ n) (ev : Even n) :
    0 < bench n := by
  have h : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact lt_of_lt_of_le (by positivity) (bench_lower hn ev)

theorem candidate_short (hn : 72 ≤ n) (ev : Even n)
    (hc : centralMass n ≤ threshold n) :
    exactPairs n (n/2) (5*n/8) ≤ bench n / 20000 := by
  have he := target_lower n
  unfold target at he
  have hi := reflected_all (by omega) ev
  have hs := sigma_ge (by omega) ev
  have hg : (1:ℝ) ≤ ZwsAudit.k n := by
    exact_mod_cast (show 1 ≤ ZwsAudit.k n from le_max_left _ _)
  have hk := kp n
  have hm : (n:ℝ)*sigma n ≤ 9 * bench n := by
    unfold bench
    linarith only [mul_le_mul_of_nonneg_right (mid_width hn) (zero_le_one.trans hs)]
  have h0 := mul_le_mul_of_nonneg_left hg (bench_positive hn ev).le
  have h : (n:ℝ)*sigma n / (180000 * ZwsAudit.k n) ≤ bench n / 20000 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hm,h0]
  linarith only [he,hi,h,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)]

theorem long_inside :
    ∀ᶠ n : ℕ in atTop, 1 ≤ long n ∧ 5*n/8 + long n < n := by
  filter_upwards [powers,scale_ready] with n hp ht
  obtain ⟨_,hu,_,hd⟩ := ht (hp 512 (by decide) (by decide))
  change 2 ≤ long n at hu
  change 16 * long n * long n ≤ n at hd
  have hr : 16 * long n ≤ 16 * long n * long n := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem forcing (g : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      (19997/20000)*bench n ≤ gainOff n ∧ actualOff n ≤ 2050 * bench n := by
  filter_upwards [rough_whole g,whole_window,eventually_ge_atTop 72,long_inside] with n hh hw hn hl
  intro ev hc
  have h := hh ev
  have hs := away_formula (hw ev).1 ev hl.1 hl.2
  change gainOff n = deltaSum n (n/2) (5*n/8) + bench n - exactPairs n (n/2) (5*n/8) at hs
  refine ⟨?_,(away_upper hl.1 (by have := hl.2; omega)).trans h.1⟩
  linarith only [hs,h.2,candidate_short hn ev hc]

#print axioms candidate_short
#print axioms forcing

end ZwsAudit.Positive
end
