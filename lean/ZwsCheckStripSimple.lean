import ZwsCheckStripReplace

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def estimate (n i j a b : ℕ) := opportunity n a b + tally n i j a b

theorem reduce (g : Global) (he : 0 < ε) :
    ∃ t : ℕ, 20 ≤ t ∧ ∀ i : ℕ, t ≤ i → ∃ s : ℕ, 2 ≤ s ∧ ∀ j : ℕ, s ≤ j →
      ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
      |exactPairs n a b - estimate n i j a b| ≤ ε * capacityAt n := by
  have hd := show 0 < ε/3 by positivity
  obtain ⟨t,ht,ha⟩ := Twins.approximate g hd
  refine ⟨t,ht,?_⟩
  intro i hi
  have h0 : 4 ≤ i := by omega
  obtain ⟨s,hs,hb⟩ := kept_close h0 hd
  refine ⟨s,hs,?_⟩
  intro j hj
  filter_upwards [ha i hi,hb j hj,replace_values h0 j hd] with n h1 h2 h3 ev a b hw
  refine (abs_sub_le _ (Twins.prediction n i a b) _).trans ?_
  rw [Twins.prediction,estimate,add_sub_add_left_eq_sub]
  refine (add_le_add (h1 ev a b hw)
    ((abs_sub_le _ (Twins.total n (kept n i j a b)) _).trans (add_le_add (h2 ev a b hw) (h3 ev a b)))).trans ?_
  exact le_of_eq (by ring)

#print axioms reduce

end ZwsAudit.Strip
end
