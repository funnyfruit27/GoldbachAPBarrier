import ZwsCheckHingeFourier

noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace ZwsAudit.Hinge
variable {x y a b z t ξ : ℝ}

theorem abs_freq (a b ξ : ℝ) : ‖transform a b ξ‖ ≤ ∫ t : ℝ, |spline a b t| := by
  unfold transform
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,le_refl]

theorem cubic_decay (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ ξ : ℝ,
        ‖∫ t : ℝ, (spline a b t:ℂ) * Complex.exp (Complex.I * ξ * t)‖ ≤
          A / (1 + |ξ|)^3 := by
  let M := ∫ t : ℝ, |spline a b t|
  have hM : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  refine ⟨128 + 8*M,by positivity,?_⟩
  intro ξ
  change ‖transform a b ξ‖ ≤ _
  rw [le_div_iff₀ (by positivity)]
  by_cases hx : |ξ| ≤ 1
  · have h1 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 + |ξ|)
      (by linarith : 1+|ξ| ≤ 2) 3
    exact (mul_le_mul (abs_freq a b ξ) h1 (by positivity) hM).trans
      (show M * 2^3 ≤ 128 + 8*M by linarith)
  have h1 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1 + |ξ|)
    (by linarith : 1+|ξ| ≤ 2*|ξ|) 3
  rw [mul_pow] at h1
  linarith only [mul_le_mul_of_nonneg_left h1 (norm_nonneg (transform a b ξ)),
    transform_power ha hab hb ξ,hM]

#print axioms abs_freq
#print axioms cubic_decay

end ZwsAudit.Hinge
end
