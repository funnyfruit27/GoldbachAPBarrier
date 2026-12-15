import ZwsCheckHingeSpline

noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace ZwsAudit.Hinge
variable {x y a b z t ξ : ℝ}

def primitive (z : ℝ) (r : ℂ) (x : ℝ) :=
  (r^2 * ((z:ℂ)-x)^2 + 2*r*((z:ℂ)-x) + 2) * Complex.exp (r*x)

def wave2 (z : ℝ) (r : ℂ) (x : ℝ) := (cap2 z x : ℂ) * Complex.exp (r*x)

theorem cont_wave2 (z : ℝ) (r : ℂ) : Continuous (wave2 z r) :=
  by unfold wave2 cap2 ramp; fun_prop

theorem derive (z : ℝ) (r : ℂ) (x : ℝ) :
    HasDerivAt (primitive z r) (r^3 * (((z:ℂ)-x)^2*Complex.exp (r*x))) x := by
  have hx : HasDerivAt (fun x : ℝ => (x:ℂ)) (1:ℂ) x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  have hd := hx.const_sub (z:ℂ)
  have hh := (((((hd.pow 2).const_mul (r^2)).add (hd.const_mul (2*r))).add_const 2).mul
    (hx.const_mul r).cexp)
  convert hh using 1
  · rfl
  simp only [Pi.add_apply,Pi.pow_apply]
  ring

def freqCap (z : ℝ) (r : ℂ) :=
  ∫ t : ℝ in (-3)..1, wave2 z r t

theorem initial (z : ℝ) (r : ℂ) (hz : -3 ≤ z) :
    r^3 * (∫ t : ℝ in (-3)..z, wave2 z r t) =
      2 * Complex.exp (r*z) - primitive z r (-3) := by
  have hh : (∫ t : ℝ in (-3)..z, r^3 * wave2 z r t) =
      primitive z r z - primitive z r (-3) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hz] at ht
      rw [wave2,cap2,ramp,max_eq_right (sub_nonneg.mpr ht.2)]
      push_cast
      exact derive z r t
    exact (continuous_const.mul (cont_wave2 z r)).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul] at hh
  rw [hh,show primitive z r z = 2 * Complex.exp (r*z) by simp [primitive]]

theorem cap_formula (z : ℝ) (r : ℂ) (hz : -3 ≤ z) (hz' : z ≤ 1) :
    r^3 * freqCap z r =
      2 * Complex.exp (r*z) - primitive z r (-3) := by
  have hh : (∫ t : ℝ in z..1, wave2 z r t) = 0 := by
    rw [← intervalIntegral.integral_zero (a:=z) (b:=1) (μ:=volume) (E:=ℂ)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hz'] at ht
    simp [wave2,cap_off ht.1]
  have ht := (cont_wave2 z r).intervalIntegrable (μ:=volume)
  rw [freqCap,← intervalIntegral.integral_add_adjacent_intervals (ht (-3) z) (ht z 1),
    hh,add_zero,initial z r hz]

#print axioms derive
#print axioms cap_formula

end ZwsAudit.Hinge
end
