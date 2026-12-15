import ZwsCheckPrimeMarkRightRest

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

def FixedRoom (W : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ l : ℕ in atTop, ∃ᶠ j : ℕ in atTop,
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
      -W n l j < (1/4-ε)*capacityAt n

def MassFloor : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
    c * capacityAt n < n * centralMass n

def TracksMass (W : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
    ∀ᶠ n : ℕ in atTop, Even n →
      |W n l j - (n*centralMass n - 1/4*capacityAt n)| ≤ ε * capacityAt n

theorem fixed_iff_floor {W : ℕ → ℕ → ℕ → ℝ} (ht : TracksMass W) :
    FixedRoom W ↔ MassFloor := by
  constructor
  · rintro ⟨ε,he,h0⟩
    obtain ⟨l,hl,h1⟩ := (h0.and_eventually (ht (ε/2) (by positivity))).exists
    obtain ⟨j,hj,h2⟩ := (hl.and_eventually h1).exists
    refine ⟨ε/2,by positivity,?_⟩
    filter_upwards [hj,h2] with n h3 h4 ev hg
    linarith only [h3 ev hg,(abs_le.mp (h4 ev)).2]
  · rintro ⟨c,hc,h0⟩
    refine ⟨c/2,by positivity,?_⟩
    apply Eventually.frequently
    filter_upwards [ht (c/2) (by positivity)] with l hl
    apply Eventually.frequently
    filter_upwards [hl] with j hj
    filter_upwards [hj,h0] with n ha hb ev hg
    linarith only [hb ev hg,(abs_le.mp (ha ev)).1]

def RemainingRight : Prop := FixedRoom unlistedNet

theorem right_iff_floor (g : Global) : RemainingRight ↔ MassFloor :=
  fixed_iff_floor (fun _ he => one_side_localized g he)

theorem unseen_iff_floor (g : Global) : RemainingUnseen ↔ MassFloor := by
  refine fixed_iff_floor (W:=unseenNet) ?_
  intro ε he
  filter_upwards [unseen_law g he] with l hl
  filter_upwards [hl] with j hj
  filter_upwards [hj] with n ha ev
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (ha ev)]

theorem via_right (g : Global) (h : RemainingRight) : Sieve.Original := by
  apply Sieve.goal_of_escape
  obtain ⟨ε,he,h0⟩ := h
  obtain ⟨l,hl,h1⟩ := (h0.and_eventually (one_side_needed g he)).exists
  obtain ⟨j,hj,h2⟩ := (hl.and_eventually h1).exists
  filter_upwards [hj,h2] with n h3 h4 ev hg
  exact lt_of_not_ge fun hm => (h3 ev hg).not_ge (h4 ev hm)

#print axioms fixed_iff_floor
#print axioms right_iff_floor
#print axioms unseen_iff_floor
#print axioms via_right

end ZwsAudit.PrimeMark
end
