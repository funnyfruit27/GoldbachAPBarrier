import ZwsCheckMirrorScale
import ZwsCheckMirrorCompare

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

theorem all_profiles (u : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ A C : ℕ, ∀ᶠ n : ℕ in atTop, Even n →
    ∀ M : ℕ, Real.log n ^ (B+1+C) ≤ M → (M:ℝ) ≤ Real.log n ^ A →
    ∀ f : ℕ → ℂ, band n f → tame n C f →
      ‖light n M f - (singularSeries n * power n f:ℝ)‖ ≤ ε * singularSeries n * power n f := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*budget/ε)] with B a b A C
  filter_upwards [weighted_sw A (2*A+C+1),log_geometry A,
    Sampling.log_nat_top.eventually (eventually_ge_atTop 2),
    Sampling.log_nat_top.eventually (eventually_ge_atTop (28/ε)),
    (Real.tendsto_log_atTop.comp Sampling.log_nat_top).eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with n sw geo l t ll hn ev M y z f h w
  obtain ⟨hr,r,v⟩ := cutoff l a y w
  have n₁ : 1 ≤ n := by omega
  have m₁ : 1 ≤ M := by omega
  have l₀ : 0 < Real.log n := by linarith
  have ha := (compare_all h n₁ m₁ (geo M z) (by positivity) (sw M m₁ z)).trans
    (global_allowance l u t w z)
  have hb := (series_bound (vanishes h n₁) n₁ ev (by linarith) hr r (geo M z) v).trans
    (local_allowance l hn ll u b a f)
  have hbc : ‖(partialModel n M f:ℂ) - ((singularSeries n * power n f:ℝ):ℂ)‖ ≤
      ε/2 * singularSeries n * power n f := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ha hbc).trans_eq (by ring))

def majorCut (D n : ℕ) := denom D n

/-- A single set of arcs for every admissible profile at that integer. -/
theorem weighted_minor (u : 0 < ε) (C : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
    ∀ f : ℕ → ℂ, band n f → tame n C f →
      |-(shade n (majorCut D n) f).re - (singularSeries n * power n f - whole n f)| ≤
        ε * singularSeries n * power n f := by
  obtain ⟨B,hb⟩ := eventually_atTop.1 (all_profiles u)
  filter_upwards [eventually_ge_atTop (B+1+C)] with D d
  filter_upwards [hb B le_rfl (D+1) C,log_geometry (D+1),
      Sampling.log_nat_top.eventually (eventually_ge_atTop 2)] with n h g l ev f v w
  obtain ⟨r,s⟩ := denom_bounds l D
  have l₁ : 1 ≤ Real.log n := by linarith
  have m : 1 ≤ denom D n := by exact_mod_cast (one_le_pow₀ l₁ (n:=D)).trans r
  have y := h ev _ ((pow_le_pow_right₀ l₁ d).trans r) s f v w
  have q := (Complex.abs_re_le_norm _).trans y
  rw [Complex.sub_re,Complex.ofReal_re] at q
  have z := congrArg Complex.re (separate m (g _ s) f)
  rw [Complex.ofReal_re,Complex.add_re] at z
  unfold majorCut
  rwa [show -(shade n (denom D n) f).re - (singularSeries n * power n f - whole n f) =
    (light n (denom D n) f).re - singularSeries n * power n f by linarith only [z]]

#print axioms all_profiles
#print axioms weighted_minor

end ZwsAudit.Mirror
end
