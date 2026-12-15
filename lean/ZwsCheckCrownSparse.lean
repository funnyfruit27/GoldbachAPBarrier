import ZwsCheckCrownJoint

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

def Scarce : Prop :=
  ∀ c : ℝ, 0 < c → ∃ᶠ i : ℕ in atTop, ∃ᶠ j : ℕ in atTop,
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
      (strong n i j).card * log n ^ 2 * stretch i ^ 5 < c * capacityAt n

theorem via_count (g : Global) (h : Scarce) : Sieve.Original := by
  apply Sieve.goal_of_escape
  obtain ⟨c,hc,h1⟩ := many g
  obtain ⟨i,hi,h2⟩ := ((h c hc).and_eventually h1).exists
  obtain ⟨j,hj,h3⟩ := (hi.and_eventually h2).exists
  filter_upwards [hj,h3] with n h4 h5 ev hg
  by_contra! hm
  exact (h4 ev hg).not_ge (h5 ev hm)

def Remaining : Prop :=
  ∀ B : ℝ, 0 < B → ∃ i : ℕ, 30 ≤ i ∧ ∃ᶠ j : ℕ in atTop,
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → ∃ M K,
      smoothAt (border n i) M ∧ smoothAt (border n i) K ∧
        B * unitRate i * capacityAt n ≤ adj n i j (start n) (stop n) M K

theorem lower (g : Global) (h : Remaining) : Twins.Lower := by
  obtain ⟨C,hC,hh⟩ := uniform g
  obtain ⟨i,hi,ha⟩ := h (C+1) (by positivity)
  obtain ⟨j,hj,hb⟩ := (ha.and_eventually (hh i hi)).exists
  refine ⟨unitRate i,rate_pos i,?_⟩
  filter_upwards [hj,hb,eventually_ge_atTop 1] with n h1 h2 hn ev hg
  obtain ⟨M,K,hm,hk,h3⟩ := h1 ev hg
  have h4 := (abs_le.mp (h2 ev _ _ (full n) M K hm hk)).1
  rw [total_pair hn] at h4
  linarith only [h3,h4]

#print axioms via_count
#print axioms lower

end ZwsAudit.Crown
end
