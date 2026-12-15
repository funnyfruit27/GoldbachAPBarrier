import ZwsCheckCubeBase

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

variable {φ : ℝ → ℝ}

lemma box_bound (x : ℝ) (hb : ∀ t ∈ Set.Icc (0:ℝ) gap, |φ (x+t)| ≤ C) :
    |box φ x| ≤ C := by
  have hg := Shell.gap_pos
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t => φ (x+t)) (a:=0) (b:=gap) (C:=C)
    (fun t ht => by rw [Set.uIoc_of_le hg.le] at ht;simpa using hb t ⟨ht.1.le,ht.2⟩)
  rw [Real.norm_eq_abs,sub_zero,abs_of_pos hg] at h
  rwa [box,abs_div,abs_of_pos hg,div_le_iff₀ hg]

lemma box_identity (x : ℝ) (hb : ∀ t ∈ Set.Icc (0:ℝ) gap, φ (x+t) = C) :
    box φ x = C := by
  have hg := Shell.gap_pos
  have h : Set.EqOn (fun t => φ (x+t)) (fun _ => C) (Set.uIcc 0 gap) := by
    rw [Set.uIcc_of_le hg.le]
    exact fun t ht => hb t ht
  rw [box,intervalIntegral.integral_congr h,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  field_simp

lemma twice_identity (x : ℝ) (hb : ∀ t ∈ Set.Icc (0:ℝ) (2*gap), φ (x+t) = C) :
    box (box φ) x = C := by
  refine box_identity x fun u hu => box_identity _ fun v hv => ?_
  rw [add_assoc]
  exact hb _ ⟨add_nonneg hu.1 hv.1,by linarith only [hu.2,hv.2]⟩

lemma box_nn (h : ∀ x, 0 ≤ φ x) (x : ℝ) : 0 ≤ box φ x := by
  have hg := Shell.gap_pos
  exact div_nonneg (intervalIntegral.integral_nonneg hg.le (fun t _ => h (x+t))) hg.le

lemma profile_nn (x : ℝ) : 0 ≤ profile x :=
  box_nn (box_nn fun t => (clip_limits t).1) x

lemma profile_edge (x a : ℝ) (ha : 0 ≤ a) :
    |profile x - profile (x-a)| ≤ a/gap := by
  change |Wave.diff (box (box clip)) [a] x| ≤ _
  rw [diff_box (box_cont clip_cont)]
  have he : Wave.diff (box clip) [a] = box (Wave.diff clip [a]) :=
    funext (diff_box clip_cont [a])
  rw [he]
  have ht (y : ℝ) : |Wave.diff clip [a] y| ≤ a/gap := by
    simpa only [Wave.diff,one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using clip_edge y a ha
  exact box_max (box_max ht) x

#print axioms box_bound
#print axioms twice_identity
#print axioms profile_nn
#print axioms profile_edge

end ZwsAudit.Cube
end
