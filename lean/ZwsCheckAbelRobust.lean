import ZwsCheckAbelErase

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

def restAt (n i j : ℕ) (V : Finset ℕ) :=
  ∑ p ∈ Crown.common n i j \ V, modelValue n p

theorem robust (g : Global) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      Even n → centralMass n ≤ ZwsAudit.threshold n → ∀ V : Finset ℕ, V ⊆ Crown.common n i j →
      V.card * log n ^ 2 * Crown.stretch i ^ 2 ≤ δ * capacityAt n →
        (1/4-ε)*capacityAt n ≤ -restAt n i j V := by
  obtain ⟨δ,hd,h⟩ := thin (ε/2) (by positivity)
  refine ⟨δ,hd,?_⟩
  filter_upwards [Crown.deficit g (show 0 < ε/2 by positivity)] with i hi
  filter_upwards [hi] with j hj
  filter_upwards [hj,h i] with n h1 h2 ev hm V hv hh
  have heq : restAt n i j V = Crown.whole n i j - ∑ p ∈ V, modelValue n p :=
    sum_sdiff_eq_sub hv
  have ht := (abs_le.mp ((abs_sum_le_sum_abs ..).trans (h2 ev j V hv hh))).1
  linarith only [heq,ht,h1 ev hm]

#print axioms robust

end ZwsAudit.Abel
end
