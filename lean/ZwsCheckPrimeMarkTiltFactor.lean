import ZwsCheckPrimeMarkTiltCut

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

open SpectralChen.Wave
def tiltBand (n : ℕ) (α : ℝ) := Nat.primesLE (powerAt n α) \ Nat.primesLE (powerAt n (α/2))
def unitCorr (n : ℕ) (α : ℝ) :=
  log n * unitFraction (lawMod n α) * twinHead (powerAt n α) /
    ((∏' p : ℕ, twin p) * corrFar n (powerAt n α))

lemma power_far (ha : 0 < α) :
    Tendsto (fun n => corrFar n (powerAt n α)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (law_exp_tends ha) ?_ ?_
  · filter_upwards [power_ge ha 4,eventually_ge_atTop 1] with n hz hn
    exact (corrFar_control hn hz).1
  filter_upwards [power_ge ha 4,eventually_ge_atTop 1] with n hz hn
  exact (corrFar_control hn hz).2

lemma unitCorr_tends (ha : 0 < α) :
    Tendsto (fun n => unitCorr n α) atTop (𝓝 (lawScale α)) := by
  have ht := twinHead_tends.comp (tendsto_atTop.2 (power_ge ha))
  have hz := (tendsto_const_nhds (x:=(∏' p : ℕ, twin p))).mul (power_far ha)
  have hp := twin_pos
  have hh := ((scaled_unit_limit ha).mul ht).div hz (by positivity)
  rw [mul_one,mul_div_cancel_right₀ _ hp.ne'] at hh
  exact hh

lemma unitCorr_exact (hn : 1 ≤ n) (ev : Even n) (hz : 4 ≤ powerAt n α) :
    unitCorr n α * sigma n =
      log n * Sieve.density (localMass n) (Nat.primesLE (powerAt n α)) := by
  have hp := twin_pos
  have hc := zero_lt_one.trans_le (corrFar_control hn hz).1
  rw [unitCorr,full_corr n (powerAt n α),lawMod,fact_fraction,
    show Nat.primesLE (powerAt n α) = head (powerAt n α) by rw [head,Nat.floor_natCast],
    local_expand hn ev (by omega)]
  field_simp

#print axioms power_far
#print axioms unitCorr_tends
#print axioms unitCorr_exact

end ZwsAudit.PrimeMark
end
