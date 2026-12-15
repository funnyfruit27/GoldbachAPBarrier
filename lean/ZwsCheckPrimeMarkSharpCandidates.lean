import ZwsCheckPrimeMarkSharpMost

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

lemma fixed_room : ∀ᶠ n : ℕ in atTop, Even n →
    |centerDeficit n| ≤ (1/16)*capacityAt n → ZwsAudit.threshold n < centralMass n := by
  filter_upwards [level_asymptotic (by norm_num : (0:ℝ)<1),
    logNatTop.eventually (eventually_ge_atTop (8*(lead+1))),
    logNatTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop 2] with n hv hl hl' hn ev h
  have hp : (0:ℝ) < n := by positivity
  have hc : 0 < capacityAt n := by
    rw [capacityAt]
    exact mul_pos (zero_lt_one.trans_le (sigma_ge hn ev)) hp
  have hu : 8*(lead+1) ≤ log n^2 :=
    le_trans hl (le_self_pow₀ (show 1 ≤ log n from hl') (by decide : (2:ℕ)≠0))
  have h0 : 0 < log n := zero_lt_one.trans_le hl'
  have hs : limitMass n ≤ capacityAt n/8 := by
    apply (hv ev).2.trans
    rw [logUnit,←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu hc.le]
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [limitMass] at hs
  rw [centerDeficit] at h
  linarith only [hc,hs,abs_le.mp h]

theorem sharp_candidates (g : Global) (ha : α < 1/4) (he : 0 < ε) :
    SharpFew 8 (fun n => ZwsAudit.threshold n < centralMass n ∧
      |centerDeficit n| < ε * capacityAt n ∧
      ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      |loss n D H| < ε * capacityAt n) := by
  let δ := min (1/16:ℝ) (ε/2)
  have hd : 0 < δ := by unfold δ; positivity
  have h1 : δ/2 ≤ 1/16 := by linarith only [show δ ≤ 1/16 from min_le_left ..]
  have h2 : δ < ε := (min_le_right ..).trans_lt (half_lt_self he)
  refine (loss_sharp_joint g ha 0 hd).lift ?_
  filter_upwards [fixed_room,eventually_ge_atTop 2] with n hr hn ev hv
  have hc : 0 < capacityAt n := by
    rw [capacityAt]
    exact mul_pos (zero_lt_one.trans_le (sigma_ge hn ev)) (by positivity)
  have hm := hv.1.2
  rw [logUnit,pow_zero,div_one] at hm
  refine ⟨hr ev (hm.trans (mul_le_mul_of_nonneg_right h1 hc.le)),
    hm.trans_lt (mul_lt_mul_of_pos_right ((half_lt_self hd).trans h2) hc),?_⟩
  intro D hD H hH
  have hx := hv.2 D hD H hH
  rw [logUnit,pow_zero,div_one] at hx
  exact hx.trans_lt (mul_lt_mul_of_pos_right h2 hc)

#print axioms fixed_room
#print axioms sharp_candidates

end ZwsAudit.PrimeMark
end
