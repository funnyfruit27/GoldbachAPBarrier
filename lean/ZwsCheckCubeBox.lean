import ZwsCheckCubeWhole

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory SpectralChen
open ZwsAudit.Shell
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def box (φ : ℝ → ℝ) (x : ℝ) := (∫ t in (0:ℝ)..gap, φ (x+t)) / gap

variable {φ : ℝ → ℝ}

lemma box_range (φ : ℝ → ℝ) (x : ℝ) :
    box φ x = (∫ t in x..x+gap, φ t) / gap := by
  rw [box,intervalIntegral.integral_comp_add_left,add_zero]

lemma box_cont (hf : Continuous φ) : Continuous (box φ) := by
  have h : Continuous fun x => ∫ t in (0:ℝ)..x, φ t :=
    intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0
  have he : box φ = fun x => ((∫ t in (0:ℝ)..x+gap, φ t) - ∫ t in (0:ℝ)..x, φ t) / gap := by
    ext x
    rw [box_range,intervalIntegral.integral_interval_sub_left
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  rw [he]
  exact ((h.comp (continuous_id.add continuous_const)).sub h).div_const _

lemma box_max (hb : ∀ x, |φ x| ≤ C) (x : ℝ) :
    |box φ x| ≤ C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t => φ (x+t)) (a:=0) (b:=gap) (C:=C)
    (fun t _ => by simpa using hb (x+t))
  rw [Real.norm_eq_abs,sub_zero,abs_of_pos gap_pos] at h
  rwa [box,abs_div,abs_of_pos gap_pos,div_le_iff₀ gap_pos]

lemma box_edge (hf : Continuous φ) (hb : ∀ x, |φ x| ≤ C) (hz : 0 ≤ Z) (x : ℝ) :
    |box φ x - box φ (x-Z)| ≤ (2/gap)*C*Z := by
  have hh (a : ℝ) : |∫ t in a-Z..a, φ t| ≤ C*Z := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=φ) (a:=a-Z) (b:=a) (C:=C) (fun t _ => by simpa using hb t)
    rwa [Real.norm_eq_abs,sub_sub_cancel,abs_of_nonneg hz] at h
  rw [box_range,box_range,← sub_div,abs_div,abs_of_pos gap_pos,div_le_iff₀ gap_pos,
    intervalIntegral.integral_interval_sub_interval_comm'
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    show x-Z+gap=x+gap-Z by ring]
  have h := (abs_sub (∫ t in x+gap-Z..x+gap, φ t)
    (∫ t in x-Z..x, φ t)).trans (add_le_add (hh (x+gap)) (hh x))
  exact h.trans_eq (by have := Shell.gap_pos;field_simp;ring)

#print axioms box_cont
#print axioms box_max
#print axioms box_edge

end ZwsAudit.Cube
end
