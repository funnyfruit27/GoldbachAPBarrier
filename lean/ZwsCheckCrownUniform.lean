import ZwsCheckCrownDist

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Crown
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem uniform (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 30 ≤ i →
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      ∀ M K, smoothAt (border n i) M → smoothAt (border n i) K →
      |exactPairs n a b - adj n i j a b M K| ≤ C * unitRate i * capacityAt n := by
  obtain ⟨A,hA,ha⟩ := signed_rate g
  obtain ⟨B,hB,hb⟩ := variation_rate g
  refine ⟨A+B,by positivity,?_⟩
  intro i hi
  filter_upwards [ha i hi,hb i hi] with j hua hub
  filter_upwards [hua,hub,border_eventually i 1] with n h1 h2 hy ev a b hw M K hm hk
  refine (abs_sub_le _ (Strip.estimate n i j a b) _).trans ?_
  have hx := screened hw hy (h2 ev a b hw) hm hk
  rw [abs_sub_comm] at hx
  have ht : |Strip.estimate n i j a b - adj n i j a b M K| ≤ B * unitRate i * capacityAt n := by
    rwa [Strip.estimate,adj,add_sub_add_left_eq_sub]
  exact (add_le_add (h1 ev a b hw) ht).trans_eq (by ring)

#print axioms uniform

end ZwsAudit.Crown
end
