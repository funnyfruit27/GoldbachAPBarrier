import ZwsCheckZeroSurplus

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem bench_pos (hn : 72 ≤ n) (ev : Even n) : 0 < bench n :=
  mul_pos (lt_of_lt_of_le (by positivity) (mid_width hn))
    (lt_of_lt_of_le zero_lt_one (sigma_ge (by omega) ev))

theorem sigma_budget (hn : 72 ≤ n) (ev : Even n) :
    sigma n * n ≤ 9 * bench n := by
  have hs : 0 ≤ sigma n := zero_le_one.trans (sigma_ge (by omega) ev)
  rw [bench]
  linarith only [mul_le_mul_of_nonneg_right (mid_width hn) hs]

theorem size_budget (hn : 72 ≤ n) (ev : Even n) :
    (n:ℝ) ≤ 9 * bench n :=
  le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (sigma_ge (by omega) ev)) (sigma_budget hn ev)

theorem miss_budget (hn : 72 ≤ n) (ev : Even n) (hl : 2 ≤ Real.log n)
    (hm : centralMass n ≤ threshold n) :
    exactPairs n (n/2) (5*n/8) ≤ bench n / Real.log n := by
  have h1 : Real.log n ≤ (ZwsAudit.k n:ℝ) := by
    rw [ZwsAudit.k,Nat.cast_max]
    apply le_max_of_le_right
    nlinarith only [Nat.lt_floor_add_one (Real.log n ^ 2),hl]
  have ht : exactPairs n (n/2) (5*n/8) ≤ (n:ℝ)*sigma n / (180000 * ZwsAudit.k n) := by
    have h := target_lower n
    rw [target] at h
    linarith only [h,reflected_all (by omega) ev,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)]
  refine ht.trans ?_
  have h2 := bench_pos hn ev
  have h3 : 0 < Real.log n := by linarith
  have h4 := kp n
  rw [div_le_div_iff₀ (by positivity) h3]
  linarith only [mul_le_mul_of_nonneg_right (sigma_budget hn ev) h3.le,
    mul_le_mul_of_nonneg_left h1 h2.le, mul_pos h2 h4]

theorem shrink (hK : 0 < K) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
        K * (Real.sqrt t * sigma n * n + tol n 1) + exactPairs n (n/2) (5*n/8) <
          ε * bench n := by
  refine ⟨min 1 ((ε/(18*K))^2),by positivity,min_le_left _ _,fun t ht hu => ?_⟩
  have h1 := Real.sqrt_le_sqrt (le_trans hu (min_le_right _ _))
  rw [Real.sqrt_sq (by positivity)] at h1
  have hK1 := (le_div_iff₀ (by positivity : 0 < 18*K)).mp h1
  filter_upwards [eventually_ge_atTop 72,logNatTop.eventually (eventually_ge_atTop 2),
    logNatTop.eventually (eventually_gt_atTop ((18*K+2)/ε))] with n hn hl hx ev hm
  have h2 := (div_lt_iff₀ he).mp hx
  have hb := bench_pos hn ev
  have hh : 0 < Real.log n := by linarith
  have h3 : K*(Real.sqrt t*sigma n*n) ≤ (ε/2)*bench n := by
    linarith only [mul_le_mul_of_nonneg_left (sigma_budget hn ev) (mul_nonneg hK.le (Real.sqrt_nonneg t)),
      mul_le_mul_of_nonneg_right hK1 hb.le]
  have h4 : K * tol n 1 + exactPairs n (n/2) (5*n/8) < (ε/2)*bench n := by
    refine lt_of_le_of_lt (add_le_add_right (miss_budget hn ev hl hm) _) ?_
    rw [tol,pow_one,← mul_div_assoc,← add_div,div_lt_iff₀ hh]
    linarith only [mul_le_mul_of_nonneg_left (size_budget hn ev) hK.le,
      mul_lt_mul_of_pos_right h2 hb]
  linarith only [h3,h4]

#print axioms miss_budget
#print axioms shrink

end ZwsAudit.Hinge
end
