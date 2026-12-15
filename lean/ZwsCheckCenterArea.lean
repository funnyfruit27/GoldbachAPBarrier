import ZwsCheckCenterReady

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Center
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def cube (x : ℝ) := (max 0 x)^3
def peak (z x : ℝ) := cube (z-x)
def sweep (z t : ℝ) := 6 * (z-t)

lemma straight (z : ℝ) :
    (∫ t in (0:ℝ)..z, sweep z t) = 3 * z^2 := by
  rw [show 3*z^2 = (6*z*z-3*z^2) - (6*z*0-3*(0:ℝ)^2) by ring]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => 6*z*t-3*t^2) ?_
    ((show Continuous (sweep z) by unfold sweep;fun_prop).intervalIntegrable _ _)
  intro t _
  have h := ((hasDerivAt_id' t).const_mul (6*z)).sub (((hasDerivAt_id' t).pow 2).const_mul 3)
  convert h using 1
  unfold sweep
  ring

lemma bottom (h : 0 ≤ α) (hx : α ≤ β) :
    (∫ t in (0:ℝ)..α, sweep Z t * ramp t β) = 0 := by
  conv_rhs => rw [← intervalIntegral.integral_zero (a:=0) (b:=α) (μ:=volume) (E:=ℝ)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le h] at ht
  change sweep Z t * ramp t β = (0:ℝ)
  rw [ramp,max_eq_left (sub_nonpos.mpr (ht.2.trans hx)),mul_zero]

lemma tip (hz : α ≤ Z) :
    (∫ t in α..Z, sweep Z t * ramp t α) = peak Z α := by
  let g : ℝ → ℝ := fun x => (3*(Z-α))*(x-α)^2-2*(x-α)^3
  have h1 : peak Z α = g Z - g α := by
    rw [peak,cube,max_eq_right (sub_nonneg.mpr hz)]
    unfold g
    ring
  rw [h1]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=g) ?_
    ((show Continuous (fun t => sweep Z t * ramp t α) by unfold sweep ramp;fun_prop).intervalIntegrable _ _)
  intro t ht
  rw [Set.uIcc_of_le hz] at ht
  rw [sweep,ramp,max_eq_right (sub_nonneg.mpr ht.1)]
  have h := (hasDerivAt_id' t).sub_const α
  convert ((h.pow 2).const_mul (3*(Z-α))).sub ((h.pow 3).const_mul 2) using 1
  ring

theorem area (hz : 0 ≤ Z) (ha : 0 ≤ α) :
    (∫ t in (0:ℝ)..Z, sweep Z t * ramp t α) = peak Z α := by
  rcases le_total Z α with h|h
  · rw [bottom hz h,peak,cube,max_eq_left (sub_nonpos.mpr h)]
    norm_num
  have hc : Continuous (fun t => sweep Z t * ramp t α) := by unfold sweep ramp;fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 α) (hc.intervalIntegrable _ _),bottom ha le_rfl,zero_add,tip h]

#print axioms straight
#print axioms area

end ZwsAudit.Center
end
