import ZwsCheckPrimeMarkCore

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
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

def Remaining5 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ l : ℕ in atTop, ∃ᶠ j : ℕ in atTop,
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
      -residual5 n l j (start n) (stop n) < (1/4-ε)*capacityAt n

theorem escape5 (g : Global) (h : Remaining5) :
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → ZwsAudit.threshold n < centralMass n := by
  obtain ⟨ε,he,h0⟩ := h
  obtain ⟨l,hl,h1⟩ := (h0.and_eventually (demand5 g he)).exists
  obtain ⟨j,hj,h2⟩ := (hl.and_eventually h1).exists
  filter_upwards [hj,h2] with n h3 h4 ev hg
  exact lt_of_not_ge fun hm => (h3 ev hg).not_ge (h4 ev hm)

theorem bridge5 (g : Global) (h : Remaining5) : Sieve.Original :=
  Sieve.goal_of_escape (escape5 g h)

#print axioms escape5
#print axioms bridge5

end ZwsAudit.PrimeMark
end
