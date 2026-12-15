import ZwsCheckPrimeMarkMovingLine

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

def MovingRoom (A : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Even n →
    ∃ y h, rangeChoice n y h A ∧ δ * logUnit n A < excess n y h

def MassRoom (A : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Even n →
    δ * logUnit n A < trueExcess n

def UniformRoom (A : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Even n →
    ∀ y h, rangeChoice n y h A → δ * logUnit n A < excess n y h

theorem moving_to_true (g : Global) (ha : MovingRoom A) : MassRoom A := by
  obtain ⟨δ,hδ,h⟩ := ha
  have he : 0 < δ/2 := by positivity
  refine ⟨δ/2,he,?_⟩
  filter_upwards [excess_rate g A he,h] with n hs hn ev
  obtain ⟨y,h,hr,hv⟩ := hn ev
  linarith only [hv,(abs_le.mp (hs ev y h hr)).2]

theorem true_to_uniform (g : Global) (ha : MassRoom A) : UniformRoom A := by
  obtain ⟨δ,hδ,h⟩ := ha
  have he : 0 < δ/2 := by positivity
  refine ⟨δ/2,he,?_⟩
  filter_upwards [excess_rate g A he,h] with n hs hn ev y h hr
  linarith only [hn ev,(abs_le.mp (hs ev y h hr)).1]

theorem uniform_to_moving (ha : UniformRoom A) : MovingRoom A := by
  obtain ⟨δ,hδ,h⟩ := ha
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h,moving_exists A] with n hh ht ev
  have hr := ht.2 (sweepTop n) (mem_Icc.mpr ⟨ht.1,le_rfl⟩)
  exact ⟨_,_,hr,hh ev _ _ hr⟩

theorem moving_iff_true (g : Global) (A : ℕ) : MovingRoom A ↔ MassRoom A :=
  ⟨moving_to_true g,fun h => uniform_to_moving (true_to_uniform g h)⟩

theorem moving_iff_uniform (g : Global) (A : ℕ) : MovingRoom A ↔ UniformRoom A :=
  ⟨fun h => true_to_uniform g (moving_to_true g h),uniform_to_moving⟩

theorem moving_escape (g : Global) (ha : MovingRoom A) :
    ∀ᶠ n : ℕ in atTop, Even n → ZwsAudit.threshold n < centralMass n := by
  obtain ⟨δ,hδ,h⟩ := moving_to_true g ha
  filter_upwards [h,eventually_ge_atTop 2,logNatTop.eventually (eventually_gt_atTop 0)]
    with n hh hn hl ev
  have ht := (mul_pos hδ (logUnit_pos hn ev hl A)).trans (hh ev)
  exact lt_of_mul_lt_mul_left (sub_pos.mp ht) (Nat.cast_nonneg n)

theorem via_moving (g : Global) (ha : MovingRoom A) : Sieve.Original := by
  apply Sieve.goal_of_escape
  filter_upwards [moving_escape g ha] with n hh ev _
  exact hh ev

#print axioms moving_to_true
#print axioms true_to_uniform
#print axioms uniform_to_moving
#print axioms moving_iff_true
#print axioms moving_iff_uniform
#print axioms moving_escape
#print axioms via_moving

end ZwsAudit.PrimeMark
end
