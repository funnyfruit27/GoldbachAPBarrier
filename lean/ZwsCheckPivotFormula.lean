import ZwsCheckPivotSample

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Pivot
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma square_expand (f : ℕ → ℝ) (Q x : ℕ) :
    poly f Q x ^ 2 =
      ∑ d ∈ Icc 1 Q, ∑ e ∈ Icc 1 Q, if d.lcm e ∣ x then f d * f e else 0 := by
  rw [sq,poly,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [Nat.lcm_dvd_iff]
  by_cases ha : d ∣ x <;> by_cases hb : e ∣ x <;> simp [ha,hb]

theorem quad_mult (f : ℕ → ℝ) (Q h z t : ℕ) (c : Bool) :
    (quadraticSieve f Q h z c).multSum t =
      ∑ x ∈ stem h, if t ∣ foot h x then poly f Q (corner c h x)^2 else 0 := by
  rw [BoundingSieve.multSum]
  change (∑ u ∈ (stem h).image (foot h), if t ∣ u then onImage f Q h c u else 0) = _
  rw [sum_image (foot_inj h)]
  exact sum_congr rfl fun x hx => by rw [onImage_eq f Q c hx]

lemma line_sum (h z t m : ℕ) (c : Bool) (B : ℝ) :
    (∑ x ∈ stem h, if t ∣ foot h x then
      (if m ∣ corner c h x then B else 0) else 0) =
      B * (lineSieve h m (centerAt c h) z).multSum t := by
  rw [line_mult,mul_comm,← nsmul_eq_mul,← sum_const,path,sum_filter,sum_filter]
  refine sum_congr rfl fun x hx => ?_
  simp only [in_corner hx c m]
  split_ifs <;> rfl

#print axioms square_expand
#print axioms quad_mult
#print axioms line_sum

end ZwsAudit.Pivot
end
