import ZwsCheckRackRoof
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rack
set_option exponentiation.threshold 12000
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma cubic {a b : ℝ} (ha : a ≤ b) {f : ℝ → ℝ} (w x y z : ℝ)
    (e : ∀ t : ℝ, f t = w + x*t^1 + y*t^2 + z*t^3) :
    (∫ t in Set.Icc a b, f t) =
    w*(b-a) + x*((b^2-a^2)/2) + y*((b^3-a^3)/3) + z*((b^4-a^4)/4) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha]
  simp_rw [e]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add,
      intervalIntegral.integral_add,intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  · norm_num [smul_eq_mul]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

def section3 (x : ℝ) :=
  875/26 - 11125/78*x + 6875/26*x^2 - 15625/78*x^3

def section4 (x : ℝ) := 2/25 - 2/5*x + x^2/2

lemma three_inner {x : ℝ} (h : x ≤ 3/5) :
    (∫ y in Set.Icc (1/5) (4/5-x), roof x y) = section3 x := by
  refine (cubic (by linarith : (1:ℝ)/5 ≤ 4/5-x) (f:=roof x)
    (4250/39 - 3125/13*x + 3125/13*x^2) (-3125/13 + 3125/13*x)
    (3125/13) 0 (fun t => by unfold roof coeff; ring)).trans ?_
  unfold section3
  ring

lemma three_outer :
    (∫ x in Set.Icc (1/5) (3/5), section3 x) = 100/39 := by
  refine (cubic (by norm_num : (1:ℝ)/5 ≤ 3/5) (f:=section3)
    (875/26) (-11125/78) (6875/26) (-15625/78) (fun t => by unfold section3; ring)).trans ?_
  norm_num

lemma four_inner {x : ℝ} (h : x ≤ 2/5) :
    (∫ y in Set.Icc (1/5) (3/5-x), (3/5-x-y)) = section4 x := by
  refine (cubic (by linarith : (1:ℝ)/5 ≤ 3/5-x) (f:=fun y => 3/5-x-y)
    (3/5-x) (-1) 0 0 (fun t => by ring)).trans ?_
  unfold section4
  ring

lemma four_outer :
    (∫ x in Set.Icc (1/5) (2/5), section4 x) = 1/750 := by
  refine (cubic (by norm_num : (1:ℝ)/5 ≤ 2/5) (f:=section4)
    (2/25) (-2/5) (1/2) 0 (fun t => by unfold section4; ring)).trans ?_
  norm_num

#print axioms cubic
#print axioms three_inner
#print axioms three_outer
#print axioms four_inner
#print axioms four_outer

end ZwsAudit.Rack
end
