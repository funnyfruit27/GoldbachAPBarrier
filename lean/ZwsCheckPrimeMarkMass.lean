import ZwsCheckPrimeMarkLinear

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

theorem mass_linear (hv : 6 ≤ v) :
    ∀ᶠ n : ℕ in atTop,
      |tiltMass n (firstBand n v) - slope*widthAt v| ≤ 100*widthAt v^2 ∧
        tiltMass n (firstBand n v) ≤ 8*widthAt v := by
  have hw := width_pos v
  filter_upwards [cut_ge_nat v 2, eventually_ge_atTop 1,
    logNatTop.eventually (eventually_gt_atTop 0),
    logNatTop.eventually (eventually_ge_atTop (18*log 2 / widthAt v)),
    logNatTop.eventually (eventually_ge_atTop ((2*Abel.toll+log 2)/widthAt v^2))]
    with n hz hn hl hm ht
  have he := (log_band_error hv hn hz).trans ((div_le_iff₀' (sq_pos_of_pos hw)).mp ht)
  exact mass_bound hw (width_le hv) hl he (linear_band hv hn hz hl ((div_le_iff₀' hw).mp hm))

#print axioms mass_linear

end ZwsAudit.PrimeMark
end
