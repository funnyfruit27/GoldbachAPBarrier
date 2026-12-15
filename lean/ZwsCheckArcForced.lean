import ZwsCheckArcCentre

noncomputable section
open SpectralChen Finset Filter LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Arc
open ZwsAudit.Windows
variable {N X m n p q j r A M J Y : ℕ} {t x y : ℝ}

variable {ε : ℝ} {B : ℕ}

def target (n X : ℕ) := singularSeries n * (2*(X:ℝ) + 1 - n)
def Residual (n X M : ℕ) : ℂ := minor X n M n + (target n X:ℂ)

theorem at_one_cut (a : 1 ≤ n) (d : n ≤ 2*X) (f : 8*X ≤ 5*n)
    (h : 1 ≤ M) (g : 2*(M:ℝ)^2 ≤ n) :
    ‖Residual n X M‖ ≤ ‖(weighted n X:ℂ)‖ + ‖major X n M n - (model X n:ℂ)‖ := by
  have t : target n X = model X n := by
    unfold target model
    rw [exact_length (by omega) d]
  have id : Residual n X M = (weighted n X:ℂ) - (major X n M n - (model X n:ℂ)) := by
    unfold Residual
    rw [t,split_integral X n h g]
    abel
  rw [id]
  exact norm_sub_le ..

theorem coeff_tiny (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, 8*X ≤ 5*n → centralMass n ≤ threshold n →
      ‖(weighted n X:ℂ)‖ ≤ ε * singularSeries n * n := by
  filter_upwards [small_coeff,Sampling.log_nat_top.eventually (eventually_ge_atTop 1),
    Sampling.log_nat_top.eventually (eventually_ge_atTop (1/ε))] with n h l e X x w
  rw [div_le_iff₀ u] at e
  have z : 1 / Real.log n^2 ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    exact e.trans (by nlinarith [mul_le_mul_of_nonneg_left (show Real.log n ≤ Real.log n^2 by nlinarith) u.le])
  refine (h X x w).trans ?_
  have := singularSeries_pos n
  rw [div_eq_mul_inv] at z ⊢
  linarith only [mul_le_mul_of_nonneg_right z (show 0 ≤ singularSeries n*n by positivity)]

theorem forced_minor (u : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ A : ℕ, ∀ᶠ n : ℕ in atTop,
    Even n → centralMass n ≤ threshold n →
    ∀ M : ℕ, Real.log n ^ B ≤ M → (M:ℝ) ≤ Real.log n ^ A →
      ∀ X : ℕ, n ≤ 2*X → 8*X ≤ 5*n →
        ‖Residual n X M‖ ≤ ε * singularSeries n * n := by
  have e : 0 < ε/2 := by positivity
  filter_upwards [uniform_major_all e] with B hb A
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hb (2*A))
  obtain ⟨k,hk⟩ := eventually_atTop.1 (Sampling.log_nat_top.eventually (eventually_ge_atTop 2))
  filter_upwards [eventually_ge_atTop (4:ℕ),eventually_ge_atTop (2*j),
    eventually_ge_atTop (2*k),log_geometry A,coeff_tiny e] with n a y z hg hc ev w M l r X d f
  have x : X ≤ n := by omega
  have xt : 2 ≤ X := by omega
  have t : 2 ≤ Real.log X := hk X (by omega)
  obtain ⟨ll,ls,_⟩ := log_range xt t x d
  have hl : Real.log X ^ B ≤ M :=
    (pow_le_pow_left₀ (Real.log_natCast_nonneg _) ll B).trans l
  have hr : (M:ℝ) ≤ Real.log X ^ (2*A) := by
    rw [pow_mul];exact r.trans (pow_le_pow_left₀ (Real.log_natCast_nonneg _) ls A)
  have hm : 1 ≤ M := by
    exact_mod_cast (one_le_pow₀ (by linarith : 1≤Real.log X) (n:=B)).trans hl
  have hmajor := hj X (by omega) n n M ev x d x d hl hr
  have := singularSeries_pos n
  have v := mul_le_mul_of_nonneg_left (show (X:ℝ) ≤ n by exact_mod_cast x)
    (show 0 ≤ ε/2 * singularSeries n by positivity)
  refine (at_one_cut (by omega) d f hm (hg M r)).trans ?_
  linarith only [hc X f w,hmajor,v]

#print axioms forced_minor

end ZwsAudit.Arc
end
