import ZwsCheckPivotFormula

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

lemma indicator_expand (f : ℕ → ℝ) (Q h z t : ℕ) (c : Bool) :
    (quadraticSieve f Q h z c).multSum t =
      ∑ x ∈ stem h, ∑ d ∈ Icc 1 Q, ∑ e ∈ Icc 1 Q, if t ∣ foot h x then
        (if d.lcm e ∣ corner c h x then f d * f e else 0) else 0 := by
  rw [quad_mult]
  refine sum_congr rfl fun x _ => ?_
  by_cases ht : t ∣ foot h x
  · simp only [ht,ite_true,square_expand]
  simp [ht]

theorem line_expansion (f : ℕ → ℝ) (Q h z t : ℕ) (c : Bool) :
    (quadraticSieve f Q h z c).multSum t =
      ∑ d ∈ Icc 1 Q, ∑ e ∈ Icc 1 Q, (f d * f e) *
        (lineSieve h (d.lcm e) (centerAt c h) z).multSum t := by
  rw [indicator_expand,sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => line_sum ..

theorem remainders (f : ℕ → ℝ) (Q h z t : ℕ) (c : Bool) :
    (quadraticSieve f Q h z c).rem t =
      ∑ d ∈ Icc 1 Q, ∑ e ∈ Icc 1 Q, (f d * f e) *
        (lineSieve h (d.lcm e) (centerAt c h) z).rem t := by
  rw [BoundingSieve.rem,line_expansion]
  have h1 : (quadraticSieve f Q h z c).totalMass = h * gcdForm f Q := rfl
  rw [h1,gcdForm,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [BoundingSieve.rem]
  change _ - (goldbachSieve h z).nu t * _ =
    _ * (_ - (goldbachSieve h z).nu t * ((h:ℝ)/(d.lcm e:ℝ)))
  ring

#print axioms line_expansion
#print axioms remainders

end ZwsAudit.Pivot
end
