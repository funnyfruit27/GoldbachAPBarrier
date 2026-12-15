import ZwsCheckCrownBase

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

theorem signed_rate (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 30 ≤ i →
    ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      |exactPairs n a b - Strip.estimate n i j a b| ≤ C * unitRate i * capacityAt n := by
  obtain ⟨C,hC,h⟩ := base_rate g
  refine ⟨C+2,by positivity,?_⟩
  intro i hi
  have h0 : 4 ≤ i := by omega
  obtain ⟨s,_,hs⟩ := kept_close h0 (rate_pos i)
  filter_upwards [eventually_ge_atTop s] with j hj
  filter_upwards [h i hi,hs j hj,replace_values h0 j (rate_pos i)] with n h1 h2 h3 ev a b hw
  refine (abs_sub_le _ (Twins.prediction n i a b) _).trans ?_
  rw [Twins.prediction,Strip.estimate,add_sub_add_left_eq_sub]
  refine (add_le_add (h1 ev a b hw)
    ((abs_sub_le _ (Twins.total n (kept n i j a b)) _).trans
      (add_le_add (h2 ev a b hw) (h3 ev a b)))).trans ?_
  exact le_of_eq (by ring)

#print axioms signed_rate

end ZwsAudit.Crown
end
