import ZwsCheckPrimeMarkMovingBridge
import ZwsCheckPrimeMarkMovingCount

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

lemma count_margin (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < 1-ε ∧ (1-ε)*(lead+δ) = lead+δ/2 := by
  have hb := lead_pos
  let ε := δ/(2*(lead+δ))
  refine ⟨ε,by unfold ε;positivity,sub_pos.mpr ?_,?_⟩
  · unfold ε
    exact (div_lt_one (by positivity)).mpr (by linarith)
  · unfold ε
    field_simp
    ring

theorem mass_iff_count : MassRoom 2 ↔ CountRoom := by
  constructor
  · rintro ⟨δ,hδ,h⟩
    refine ⟨δ,hδ,?_⟩
    filter_upwards [h,level_asymptotic hδ,eventually_ge_atTop 1,
      logNatTop.eventually (eventually_ge_atTop 10)] with n ha ht hn hl ev
    apply (fourth_iff (by linarith only [hl] : 0 < log n) _).mpr
    have hu := ha ev
    unfold trueExcess at hu
    linarith only [hu,(ht ev).1,(centerVolume_bounds hn hl).2]
  · rintro ⟨δ,hδ,h⟩
    have hd : 0 < δ/4 := by positivity
    obtain ⟨ε,he,hh,hx⟩ := count_margin hδ
    refine ⟨δ/4,hd,?_⟩
    filter_upwards [h,level_asymptotic hd,relative_count he,
      logNatTop.eventually (eventually_gt_atTop 0)] with n ha ht hn hl ev
    have hv := (mul_lt_mul_of_pos_left ((fourth_iff hl _).mp (ha ev)) hh).trans_le hn
    rw [← mul_assoc,hx] at hv
    unfold trueExcess
    linarith only [hv,(ht ev).2]

theorem moving_iff_count (g : Global) : MovingRoom 2 ↔ CountRoom :=
  (moving_iff_true g 2).trans mass_iff_count

theorem exact_count_target (g : Global) (hc : CountRoom) : Sieve.Original :=
  via_moving g ((moving_iff_count g).mpr hc)

#print axioms count_margin
#print axioms mass_iff_count
#print axioms moving_iff_count
#print axioms exact_count_target

end ZwsAudit.PrimeMark
end
