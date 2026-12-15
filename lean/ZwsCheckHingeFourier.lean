import ZwsCheckHingeTent

noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace ZwsAudit.Hinge
variable {x y a b z t ξ : ℝ}

def transform (a b ξ : ℝ) :=
  ∫ t : ℝ, (spline a b t:ℂ) * Complex.exp (Complex.I * ξ * t)

theorem transform_eq (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (ξ : ℝ) :
    transform a b ξ = freq b (Complex.I*ξ) - freq a (Complex.I*ξ) := by
  let r : ℂ := Complex.I*ξ
  have hx : Function.support (fun t : ℝ => (spline a b t:ℂ) * Complex.exp (r*t)) ⊆
      Set.Ioc (-3) 1 := by
    intro t ht
    apply supported ha hab hb
    change spline a b t ≠ 0
    intro he
    exact ht (by simp [he])
  have h (z : ℝ) := (cont_wave z r).intervalIntegrable (-3) 1 (μ:=volume)
  rw [transform,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-3:ℝ) 1)
    (fun t ht => not_not.mp (fun he => ht (hx he))),
    ← intervalIntegral.integral_of_le (by norm_num : (-3:ℝ) ≤ 1),
    freq,freq,← intervalIntegral.integral_sub (h b) (h a)]
  apply intervalIntegral.integral_congr
  intro t _
  simp [spline,wave,r,sub_mul]

theorem norm_phase (ξ t : ℝ) : ‖Complex.exp (Complex.I * ξ * t)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem edge_norm (ξ z : ℝ) : ‖edge z (Complex.I * ξ)‖ ≤ 4 := by
  unfold edge
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,norm_phase,norm_phase,norm_phase]
  norm_num

theorem transform_power (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (ξ : ℝ) :
    |ξ|^3 * ‖transform a b ξ‖ ≤ 16 := by
  let r := Complex.I * (ξ:ℂ)
  have hr : ‖r‖ = |ξ| := by simp [r]
  rw [← hr,← norm_pow,← norm_mul,transform_eq ha hab hb,mul_sub,
    tent_formula r (ha.trans hab) hb,tent_formula r ha (hab.trans hb),sub_sub_sub_cancel_right,
    ← mul_sub,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold r
  linarith only [edge_norm ξ a,edge_norm ξ b]

#print axioms transform_eq
#print axioms transform_power

end ZwsAudit.Hinge
end
