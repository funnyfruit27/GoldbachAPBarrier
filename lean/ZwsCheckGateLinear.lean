import ZwsCheckGateStep

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Gate
set_option exponentiation.threshold 12000
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

/-- L for the moment recurrence, evaluated on polynomial inputs. -/
def Eval (s : ℝ) (r : ℕ) (f : ℝ → ℝ) (a : ℝ) : Prop :=
  Continuous f ∧ (∫ t in (0:ℝ)..s, (1+6*(s-t))^r * f t) = a

variable {s a b : ℝ} {f g : ℝ → ℝ}

lemma Eval.add (h : Eval s r f a) (j : Eval s r g b) :
    Eval s r (fun t => f t + g t) (a+b) := by
  refine ⟨h.1.add j.1,?_⟩
  simp only [mul_add]
  rw [intervalIntegral.integral_add, h.2,j.2]
  all_goals
    apply Continuous.intervalIntegrable
    have hk : Continuous (fun t : ℝ => (1+6*(s-t))^r) := by fun_prop
  · exact hk.mul h.1
  · exact hk.mul j.1

def monoInt (s : ℝ) (k : ℕ) := s^(k+1)/((k:ℝ)+1)

lemma one_power (s : ℝ) (k : ℕ) :
    (∫ t in (0:ℝ)..s, t^k) = monoInt s k := by
  rw [integral_pow]
  simp [monoInt]

theorem ev0 (s a : ℝ) (k : ℕ) :
    Eval s 0 (fun t => a*t^k) (a*monoInt s k) := by
  refine ⟨by fun_prop,?_⟩
  simp only [pow_zero,one_mul,intervalIntegral.integral_const_mul,one_power]

theorem ev1 (s a : ℝ) (k : ℕ) :
    Eval s 1 (fun t => a*t^k)
      (a*((1+6*s)*monoInt s k - 6*monoInt s (k+1))) := by
  refine ⟨by fun_prop,?_⟩
  have e (t : ℝ) : (1+6*(s-t))^1 * (a*t^k) = a*((1+6*s)*t^k-6*t^(k+1)) := by
    rw [pow_succ t]
    ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,one_power,one_power]
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem ev2 (s a : ℝ) (k : ℕ) :
    Eval s 2 (fun t => a*t^k)
      (a*((1+6*s)^2*monoInt s k - (12*(1+6*s))*monoInt s (k+1) + 36*monoInt s (k+2))) := by
  refine ⟨by fun_prop,?_⟩
  have e (t : ℝ) : (1+6*(s-t))^2 * (a*t^k) =
      a*((1+6*s)^2*t^k - (12*(1+6*s))*t^(k+1) + 36*t^(k+2)) := by
    rw [pow_add t,pow_add t]
    ring
  simp only [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    one_power,one_power,one_power]
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem evaluate {s : ℝ} (hs : 0 ≤ s) (h : ∀ t : ℝ, 0 ≤ t → moment d r t = f t)
    (he : Eval s r f a) : moment (d+1) r s = a := by
  rw [moment_step d r hs,← he.2, intervalIntegral.integral_of_le hs,← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  rw [h x hx.1]

#print axioms Eval.add
#print axioms ev0
#print axioms ev1
#print axioms ev2
#print axioms evaluate

end ZwsAudit.Gate
end
