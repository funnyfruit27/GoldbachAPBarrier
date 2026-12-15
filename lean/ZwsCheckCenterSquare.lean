import ZwsCheckCenterArea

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

open Shell (gap)
open ZwsAudit.Cube (box box_range clip profile)

lemma square_area (ha : α ≤ 0) (hb : α ≤ β) :
    (∫ t in α..β, (max 0 t)^2) = (max 0 β)^3 / 3 := by
  have hz (y : ℝ) (hy : y ≤ 0) (hh : α ≤ y) :
      (∫ t in α..y, (max 0 t)^2) = 0 := by
    conv_rhs => rw [← intervalIntegral.integral_zero (a:=α) (b:=y) (μ:=volume) (E:=ℝ)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hh] at ht
    change (max 0 t)^2 = 0
    norm_num [max_eq_left (ht.2.trans hy)]
  rcases le_total β 0 with h|h
  · rw [hz β h hb,max_eq_left h];norm_num
  have hc : Continuous (fun t : ℝ => (max 0 t)^2) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable α 0) (hc.intervalIntegrable _ _),hz 0 le_rfl ha,zero_add,
    max_eq_right h,show β^3/3=β^3/3-(0:ℝ)^3/3 by ring]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => t^3/3) ?_
    (hc.intervalIntegrable _ _)
  intro t ht
  rw [Set.uIcc_of_le h] at ht
  rw [max_eq_right ht.1]
  convert ((hasDerivAt_id' t).pow 3).div_const 3 using 1
  ring

lemma first_cell (hx : α ≤ 0) :
    box clip α = (max 0 (α+gap))^2 / (4 * gap^2) := by
  have hg := Shell.gap_pos
  have he : (∫ t in α..α+gap, clip t) =
      ∫ t in α..α+gap, 2 * ramp t 0 / (4 * gap) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith only [hg] : α ≤ α+gap)] at ht
    change clip t = 2 * ramp t 0 / (4 * gap)
    rw [clip,ramp,sub_zero,max_eq_left (by linarith only [ht.2,hx,hg] : t-2*gap ≤ 0)]
    ring
  rw [box_range,he,intervalIntegral.integral_div,ramp_area (by linarith only [hg] : α ≤ α+gap),
    cap_off hx,sub_zero,cap2,ramp,sub_zero]
  ring

lemma first_piece (hx : α + gap ≤ 0) :
    profile α = (max 0 (α+gap+gap))^3 / (12 * gap^3) := by
  have hg := Shell.gap_pos
  have he : (∫ t in α..α+gap, box clip t) =
      ∫ t in α..α+gap, (max 0 (t+gap))^2 / (4 * gap^2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith only [hg] : α ≤ α+gap)] at ht
    exact first_cell (ht.2.trans hx)
  rw [Cube.profile,box_range,he,intervalIntegral.integral_div,
    intervalIntegral.integral_comp_add_right (fun t => (max 0 t)^2) gap,
    square_area hx (by linarith only [hg])]
  ring

#print axioms first_cell
#print axioms first_piece

end ZwsAudit.Center
end
