import ZwsCheckHingePrimitive

noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace ZwsAudit.Hinge
variable {x y a b z t ξ : ℝ}

def wave (z : ℝ) (r : ℂ) (t : ℝ) := (tent z t:ℂ) * Complex.exp (r*t)
def freq (z : ℝ) (r : ℂ) := ∫ t : ℝ in (-3)..1, wave z r t

theorem cont_wave (z : ℝ) (r : ℂ) : Continuous (wave z r) := by
  unfold wave tent cap2 ramp
  fun_prop

theorem tent_sum (z : ℝ) (r : ℂ) :
    freq z r = freqCap z r - 2 * freqCap (z-1) r + freqCap (z-2) r := by
  have he (t : ℝ) :
      wave z r t = (wave2 z r t - 2 * wave2 (z-1) r t) + wave2 (z-2) r t := by
    unfold wave wave2 tent
    push_cast
    ring
  have h (z : ℝ) := (cont_wave2 z r).intervalIntegrable (-3) 1 (μ:=volume)
  have h1 := (h (z-1)).const_mul (2:ℂ)
  rw [freq]
  simp_rw [he]
  rw [intervalIntegral.integral_add ((h z).sub h1) (h (z-2)),
    intervalIntegral.integral_sub (h z) h1,intervalIntegral.integral_const_mul]
  rfl

def edge (z : ℝ) (r : ℂ) := Complex.exp (r*z) -
  2 * Complex.exp (r*(↑(z-1:ℝ))) + Complex.exp (r*(↑(z-2:ℝ)))

theorem primitive_sum (z : ℝ) (r : ℂ) :
    primitive z r (-3) - 2 * primitive (z-1) r (-3) + primitive (z-2) r (-3) =
      2 * r^2 * Complex.exp (r*(-3)) := by
  unfold primitive
  push_cast
  ring

theorem tent_formula (r : ℂ) (hz : 0 ≤ z) (hu : z ≤ 1) :
    r^3 * freq z r = 2 * edge z r - 2 * r^2 * Complex.exp (r*(-3)) := by
  rw [tent_sum,mul_add,mul_sub,mul_left_comm _ (2:ℂ),
    cap_formula z r (by linarith) hu,
    cap_formula (z-1) r (by linarith) (by linarith),
    cap_formula (z-2) r (by linarith) (by linarith),
    ← primitive_sum z r,edge]
  ring

#print axioms tent_sum
#print axioms tent_formula

end ZwsAudit.Hinge
end
