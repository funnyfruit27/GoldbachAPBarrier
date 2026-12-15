import ZwsCheckHingePointwise
import ZwsCheckHingeSmooth

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def band (x y : ℝ) : Prop := 1/100 ≤ x ∧ x < y ∧ y ≤ 4999/10000

def spanFactor (x y : ℝ) := 2*(y-x)

theorem spanFactor_pos (h : band x y) : 0 < spanFactor x y := by
  have := h.2.1
  unfold spanFactor
  linarith

theorem weighted_profile (g : Global) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Window n a b →
    ∀ {x y : ℝ}, band x y →
      |score n a b (spline x y) - spanFactor x y * (expected a b * sigma n)| ≤
        spanFactor x y * (2 * tol n j) := by
  filter_upwards [hinge_estimate g j] with n h he a b hw x y hxy
  obtain ⟨hx,hxy,hy⟩ := hxy
  let c := expected a b * sigma n
  have hl : 0 < Real.log n := by linarith [hw.high]
  have h1 : ‖∫ t in x..y, 2*score n a b (ramp t) - 2*c‖ ≤ 4*tol n j * |y-x| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => ?_)
    rw [Set.uIoc_of_le hxy.le] at ht
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hd := h he hw t (hx.trans ht.1.le) (ht.2.trans hy)
    dsimp [c]
    linarith
  rw [intervalIntegral.integral_sub ((score_ramp_cont n a b).intervalIntegrable _ _)
    intervalIntegrable_const,integrate_score hl hxy.le (by linarith),intervalIntegral.integral_const,
    smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy.le)] at h1
  change |score n a b (spline x y) - spanFactor x y * c| ≤ _
  rw [spanFactor,show 2*(y-x)*c = (y-x)*(2*c) by ring]
  exact h1.trans (le_of_eq (by ring))

#print axioms weighted_profile

end ZwsAudit.Hinge
end
