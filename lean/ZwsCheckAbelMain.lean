import ZwsCheckAbelRobust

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

def Scarce : Prop :=
  ∀ c : ℝ, 0 < c → ∃ᶠ i : ℕ in atTop, ∃ᶠ j : ℕ in atTop,
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
      (Crown.strong n i j).card * log n ^ 2 * Crown.stretch i ^ 2 < c * capacityAt n

theorem via_count (g : Global) (h : Scarce) : Sieve.Original := by
  apply Sieve.goal_of_escape
  obtain ⟨c,hc,h1⟩ := many g
  obtain ⟨i,hi,h2⟩ := ((h c hc).and_eventually h1).exists
  obtain ⟨j,hj,h3⟩ := (hi.and_eventually h2).exists
  filter_upwards [hj,h3] with n h4 h5 ev hg
  by_contra! hm
  exact (h4 ev hg).not_ge (h5 ev hm)

#print axioms via_count

def Remaining : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ᶠ i : ℕ in atTop, ∃ᶠ j : ℕ in atTop,
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
      ∃ V : Finset ℕ, V ⊆ Crown.common n i j ∧
        V.card * log n ^ 2 * Crown.stretch i ^ 2 ≤ δ * capacityAt n ∧
        -restAt n i j V < (1/4-ε)*capacityAt n

theorem bridge (g : Global) (h : Remaining) : Sieve.Original := by
  apply Sieve.goal_of_escape
  obtain ⟨ε,he,h0⟩ := h
  obtain ⟨δ,hd,h1⟩ := robust g he
  obtain ⟨i,hi,h2⟩ := ((h0 δ hd).and_eventually h1).exists
  obtain ⟨j,hj,h3⟩ := (hi.and_eventually h2).exists
  filter_upwards [hj,h3] with n h4 h5 ev hg
  obtain ⟨V,hv,hm,hx⟩ := h4 ev hg
  by_contra! hy
  exact hx.not_ge (h5 ev hy V hv hm)

#print axioms bridge

end ZwsAudit.Abel
end
