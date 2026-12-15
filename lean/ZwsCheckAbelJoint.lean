import ZwsCheckAbelCount

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Abel
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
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
open ZwsAudit.Pivot hiding Remaining
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem simultaneous (g : Global) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      Even n → centralMass n ≤ ZwsAudit.threshold n →
      ∃ U : Finset ℕ, c * capacityAt n ≤ U.card * log n ^ 2 * Crown.stretch i ^ 2 ∧
        ∀ p ∈ U, Crown.unified n i j p := by
  obtain ⟨c,hc,h⟩ := many g
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with i hi
  filter_upwards [hi] with j hj
  filter_upwards [hj,eventually_ge_atTop 4096,cut_ge_nat j 1,
    logNatTop.eventually (eventually_ge_atTop (2*log 4)),
    logNatTop.eventually (eventually_gt_atTop 0)] with n h1 hn hz hh hl ev hm
  exact ⟨Crown.strong n i j,h1 ev hm,fun _ hp => Crown.unified_at hn hz hh hl hp⟩

#print axioms simultaneous

end ZwsAudit.Abel
end
