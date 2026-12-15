import ZwsCheckPrimeMarkTiltView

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

theorem law_ready (ha : 0 < α) (hc : 1 < C) (hh : C < lawScale α) :
    ∀ᶠ n : ℕ in atTop, Even n →
      sigma n ≤ C * pairFactor n (lawMod n α) ∧
      ∀ p ∈ centralZone n, C ≤ log p*unitFraction (lawMod n α) ∧
        C ≤ log (n-p:ℕ)*unitFraction (lawMod n α) := by
  filter_upwards [eventually_ge_atTop 1,power_ge ha 4,
    (scaled_unit_inner ha).eventually (lt_mem_nhds hh),
    (law_exp_tends ha).eventually (gt_mem_nhds hc)] with n hn hz h1 h2 ev
  constructor
  · rw [mul_comm]
    exact (sigma_compare hn ev hz).trans
      (mul_le_mul_of_nonneg_left h2.le (factor_pos ev (law_pos n α)).le)
  intro p hp
  obtain ⟨hL,_,hT,_⟩ := zone_window hn hp
  have hf := (fraction_pos (law_pos n α)).le
  exact ⟨h1.le.trans (mul_le_mul_of_nonneg_right hL hf),
    h1.le.trans (mul_le_mul_of_nonneg_right hT hf)⟩

lemma tilt_gap : 3/5 < 2*lawScale tiltPower - lawScale tiltPower * lawScale tiltPower := by
  rw [tilt_scale]
  norm_num

#print axioms law_ready
#print axioms tilt_gap

end ZwsAudit.PrimeMark
end
