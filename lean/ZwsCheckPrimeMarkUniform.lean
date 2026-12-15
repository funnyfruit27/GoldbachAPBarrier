import ZwsCheckPrimeMarkThin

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

theorem retained_law (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop, ∀ j : ℕ, 6 ≤ j →
      ∀ᶠ n : ℕ in atTop, Even n → ∀ U ⊆ growers n,
      |retainedSum n i j U - mConst*2^i*capacityAt n*tiltMass n U| ≤ C * windowError n i U := by
  obtain ⟨C,hC,h⟩ := retained_estimate g
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [h] with i hi
  intro j hj
  filter_upwards [hi j hj,scale_precision i zero_lt_one,cut_ge_nat 6 65536,
    eventually_ge_atTop 2,logNatTop.eventually (eventually_gt_atTop 0)]
    with n ha hb hy hn hl ev U hu
  have hx := tilt_nn hl hy hu
  have hs := capacity_nonneg hn ev
  refine (abs_sub_le _ (expectedAt n i * tiltMass n U) _).trans ?_
  rw [← sub_mul,abs_mul,abs_of_nonneg hx]
  refine (add_le_add (ha ev U hu) (mul_le_mul_of_nonneg_right (hb ev) hx)).trans ?_
  unfold windowError
  have ht : 0 ≤ (1 / (2:ℝ)^i) * capacityAt n := by positivity
  linarith only [ht]

#print axioms retained_law

end ZwsAudit.PrimeMark
end
