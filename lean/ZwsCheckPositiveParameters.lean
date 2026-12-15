import ZwsCheckPositiveBudget

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def small (n : ℕ) := power n 8
def long (n : ℕ) := power n 512
def depthCut (n : ℕ) := power n 1328

theorem sep (h : 1 ≤ gauge n) : small n ≤ long n ∧ long n ≤ depthCut n :=
  ⟨pow_le_pow_right₀ h (by decide : 8 ≤ 512), pow_le_pow_right₀ h (by decide : 512 ≤ 1328)⟩

theorem room :
    ∀ᶠ n : ℕ in atTop, ∀ {a b : ℕ}, Window n a b →
      Room n a (long n) (depthCut n) (gauge n) := by
  filter_upwards [powers,scale_ready] with n hp ht
  intro a b hw
  obtain ⟨hs,hu,hl,-⟩ := ht (hp 512 (by decide) (by decide))
  have he : (depthCut n:ℝ)*long n*Real.log n^3*gauge n ≤ Real.sqrt n := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.log_natCast_nonneg n) hs.log 3)
      (by positivity : (0:ℝ) ≤ (depthCut n:ℝ)*long n)) (Nat.cast_nonneg _)).trans ?_
    rw [depthCut,long,power,power,Nat.cast_pow,Nat.cast_pow,← pow_add,← pow_add,← pow_succ]
    exact (pow_le_pow_right₀ hs.vge (by decide : 1328+512+3+1 ≤ 2048)).trans hs.sqrt_bound
  refine ⟨hs,hu,hl,(sep hs.vpos).2,?_,he⟩
  have h1 : (depthCut n:ℝ)*long n ≤ Real.sqrt n := by
    unfold depthCut long power
    rw [Nat.cast_pow,Nat.cast_pow,← pow_add]
    exact (pow_le_pow_right₀ hs.vge (by decide : 1328+512 ≤ 2048)).trans hs.sqrt_bound
  have h2 : Real.sqrt n ≤ a := by
    have hn : (n:ℝ) ≤ 2*a := by exact_mod_cast hw.lower
    have ha : (2:ℝ) ≤ a := by exact_mod_cast hw.ab.1
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  exact_mod_cast h1.trans h2

theorem small_error (C : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * ((n:ℝ)/gauge n) ≤ ε * n := by
  filter_upwards [log_below 0 (C/ε),eventually_restricted] with n hh hs
  rw [pow_zero,mul_one,div_le_iff₀ he] at hh
  rw [← mul_div_assoc,div_le_iff₀ (zero_lt_one.trans_le hs.large)]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n)]

theorem approx_profiles (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {a b : ℕ}, Window n a b → ∀ F : ℕ → ℝ,
    (∀ d, |F d| ≤ 1) →
      |sumForm n a b (long n) (profile (depthCut n) F)| ≤ ε * n := by
  obtain ⟨H,hH,hr⟩ := rows g
  obtain ⟨K,hK,hg⟩ := theta_row g
  filter_upwards [room,small_error (cost H K) he] with n ht he'
  intro a b hw F hF
  exact (comparison (ht hw) hw (hr hw) hH.le hg hK.le hF).trans he'

theorem uniform_rows (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {a b : ℕ}, Window n a b → ∃ E : ℝ, 0 ≤ E ∧
      GoodRows n a b E ∧ Real.log n * depthCut n * E ≤ ε * n := by
  obtain ⟨H,hH,hr⟩ := rows g
  filter_upwards [room,small_error H he] with n ht he'
  intro a b hw
  have h := ht hw
  have hu : (1:ℝ) ≤ long n := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) h.cutoff)
  have hl := Real.log_natCast_nonneg n
  refine ⟨H*apErr n,by unfold apErr; positivity,hr hw,le_trans ?_ he'⟩
  linarith only [mul_le_mul_of_nonneg_left h.free hH.le,
    mul_le_mul_of_nonneg_left hu (by unfold apErr; positivity :
      0 ≤ Real.log n * depthCut n * (H*apErr n))]

#print axioms room
#print axioms approx_profiles
#print axioms uniform_rows

end ZwsAudit.Positive
end
