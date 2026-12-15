import ZwsCheckPrimeMarkOutside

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

def RemainingBand : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ l : ℕ in atTop, ∃ᶠ j : ℕ in atTop,
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → ∃ u : ℕ, u ≤ 15*l ∧
      -outside n l j u < (lineAt u - ε)*capacityAt n

theorem bridge_band (g : Global) (h : RemainingBand) : Sieve.Original := by
  apply Sieve.goal_of_escape
  obtain ⟨ε,he,h0⟩ := h
  obtain ⟨l,hl,h1⟩ := (h0.and_eventually (outside_cap g he)).exists
  obtain ⟨j,hj,h2⟩ := (hl.and_eventually h1).exists
  filter_upwards [hj,h2] with n h3 h4 ev hg
  obtain ⟨u,hu,hh⟩ := h3 ev hg
  exact lt_of_not_ge fun hm => hh.not_ge ((h4 ev u hu).2 hm)

theorem centered_outside (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      ∀ u : ℕ, u ≤ 15*l →
      |(-outside n l j u) - (firstConst*2^u*capacityAt n - collective n l j)| ≤
        ε * capacityAt n := by
  filter_upwards [fan_law g he] with l hl
  filter_upwards [eventually_ge_atTop 6] with j hj
  filter_upwards [hl j hj] with n hn ev u hu
  rw [← cut_split n l j u,show -outside n l j u -
    (firstConst*2^u*capacityAt n - (outside n l j u + inside n l j u)) =
    inside n l j u - firstConst*2^u*capacityAt n by ring]
  exact hn ev u hu

#print axioms bridge_band
#print axioms centered_outside

end ZwsAudit.PrimeMark
end
