import ZwsCheckPrimeMarkGuardTally

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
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

/-- Extra room above the square-root scale, needed to compare the two kinds of information. -/
def guardIndex : ℝ := 53/100
def sqrtTests (n d : ℕ) : Prop := d ≤ powerAt n (1/2)

lemma guard_gamma : exp (-Real.eulerMascheroniConstant) < 53/90 := by
  have hh := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 15
  have ht : Real.eulerMascheroniSeq 15 = 1195757/360360 - log 16 := by
    rw [Real.eulerMascheroniSeq]
    norm_num
  rw [ht,show (16:ℝ) = 2^4 from by norm_num,Real.log_pow] at hh
  norm_num at hh
  have hp := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<45/53)
  rw [← Real.log_lt_log_iff (by positivity) (by norm_num),Real.log_exp,
    show (53:ℝ)/90=(2*(45/53))⁻¹ by norm_num,Real.log_inv,Real.log_mul (by norm_num) (by norm_num)]
  linarith only [hh,hp,Real.log_two_lt_d9]

lemma guard_scale : 160/159 < lawScale guardIndex ∧ lawScale guardIndex < 10/9 := by
  have h0 := tilt_third
  unfold tiltPower at h0
  unfold lawScale guardIndex
  constructor <;> linarith only [h0,guard_gamma]

lemma guard_zone :
    ∀ᶠ n : ℕ in atTop, Even n →
      sigma n ≤ (160/159)*pairFactor n (lawMod n guardIndex) ∧
      ∀ p ∈ centralZone n,
        log p * unitFraction (lawMod n guardIndex) ∈ Set.Icc (160/159:ℝ) (10/9) ∧
        log (n-p:ℕ) * unitFraction (lawMod n guardIndex) ∈ Set.Icc (160/159:ℝ) (10/9) := by
  have ha : 0 < guardIndex := by norm_num [guardIndex]
  filter_upwards [law_ready ha (by norm_num) guard_scale.1,
    (scaled_unit_limit ha).eventually (gt_mem_nhds guard_scale.2),
    eventually_ge_atTop 1] with n h hh hn ev
  obtain ⟨h0,h1⟩ := h ev
  refine ⟨h0,fun p hp => ?_⟩
  have h2 := zone_window hn hp
  have hf := fraction_pos (law_pos n guardIndex)
  exact ⟨⟨(h1 p hp).1,(mul_le_mul_of_nonneg_right h2.2.1 hf.le).trans hh.le⟩,
    ⟨(h1 p hp).2,(mul_le_mul_of_nonneg_right h2.2.2.2 hf.le).trans hh.le⟩⟩

lemma guard_square (hn : 1 ≤ n) :
    powerAt n (1/4) * powerAt n (1/4) ≤ powerAt n (1/2) := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  refine Nat.le_floor ?_
  rw [Nat.cast_mul,show (1/2:ℝ)=1/4+1/4 by norm_num,Real.rpow_add hp]
  exact mul_self_le_mul_self (Nat.cast_nonneg _) (Nat.floor_le (by positivity))

#print axioms guard_gamma
#print axioms guard_scale
#print axioms guard_zone
#print axioms guard_square

end ZwsAudit.PrimeMark
end
