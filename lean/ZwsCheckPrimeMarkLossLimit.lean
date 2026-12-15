import ZwsCheckPrimeMarkLossTypical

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

/-- A uniform constant improvement, even allowing a new pair of cutoffs on every target. -/
def SavesFixed (α : ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Even n →
    ∃ D ∈ Icc 1 (powerAt n α), ∃ H ∈ Icc 1 (powerAt n α),
      loss n D H < (1/4-δ)*capacityAt n

/-- Arbitrarily large even targets approach the quarter for every allowed cutoff at once. -/
def SharpQuarter (α : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ X : ℕ, ∃ n : ℕ, X ≤ n ∧ Even n ∧
    ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      (1/4-ε)*capacityAt n ≤ loss n D H

theorem quarter_upper (g : Global) (ha : α < 1/4) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      loss n D H ≤ (1/4+ε)*capacityAt n := by
  filter_upwards [loss_rate g ha 0 he,eventually_ge_atTop 1] with n h hn ev D hd H hh
  have ht := (abs_le.mp (h ev D hd H hh)).2
  rw [centerDeficit,logUnit,pow_zero,div_one] at ht
  have hp : 0 ≤ n*centralMass n := by
    rw [← total_pair hn,half_character]
    exact sum_nonneg fun _ _ => pair_nn ..
  linarith only [ht,hp]

theorem saves_density (g : Global) (ha : 0 ≤ α) (hb : α < 1/4) :
    SavesFixed α ↔ PositiveDensity := by
  constructor
  · rintro ⟨δ,hδ,h⟩
    refine ⟨δ/2,half_pos hδ,?_⟩
    filter_upwards [h,loss_rate g hb 0 (half_pos hδ),eventually_ge_atTop 1,
      logNatTop.eventually (eventually_ge_atTop 10)] with n hh hs hn hl ev
    obtain ⟨D,hd,H,hH,h1⟩ := hh ev
    have hx := abs_le.mp (hs ev D hd H hH)
    rw [centerDeficit,logUnit,pow_zero,div_one] at hx
    linarith only [hx,h1,(centerVolume_bounds hn hl).2]
  rintro ⟨c,hc,h⟩
  have he : 0 < c/4 := by positivity
  refine ⟨c/4,he,?_⟩
  filter_upwards [h,loss_rate g hb 0 he,eventually_ge_atTop 2,
    logNatTop.eventually (eventually_ge_atTop 10)] with n hh hs hn hl ev
  have h0 : 1 ≤ n := by omega
  have hu : 1 ∈ Icc 1 (powerAt n α) := mem_Icc.mpr ⟨le_rfl,power_one h0 ha⟩
  have hx := abs_le.mp (hs ev _ hu _ hu)
  rw [centerDeficit,logUnit,pow_zero,div_one] at hx
  exact ⟨1,hu,1,hu,by
    linarith only [hx,hh ev,(centerVolume_bounds h0 hl).1,
      mul_nonneg hc.le (capacity_nonneg hn ev)]⟩

lemma sharp_neg (α : ℝ) : SharpQuarter α ↔ ¬ SavesFixed α := by
  simp only [SavesFixed,SharpQuarter,eventually_atTop]
  push Not
  rfl

theorem quarter_iff (g : Global) (ha : 0 ≤ α) (hb : α < 1/4) :
    SharpQuarter α ↔ ¬ PositiveDensity := by
  rw [sharp_neg,saves_density g ha hb]

#print axioms quarter_upper
#print axioms saves_density
#print axioms sharp_neg
#print axioms quarter_iff

end ZwsAudit.PrimeMark
end
