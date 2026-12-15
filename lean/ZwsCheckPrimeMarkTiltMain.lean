import ZwsCheckPrimeMarkTiltBlend
import ZwsCheckPrimeMarkTiltScale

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

def oneBandTest (n : ℕ) (α : ℝ) (d : ℕ) := TouchOne d (tiltBand n α)

def CanTune (n M : ℕ) [NeZero M] (L T : ℝ) (𝒟 : ℕ → Prop) :=
  ∀ Z ∈ Set.Icc (0:ℝ) (sigma n), ∃ w : ShortLaw n M L T 𝒟,
    w.jointMass = Z ∧ (Z = 0 → ∀ x, w.mass x true true = 0)

def MustPair (n M : ℕ) [NeZero M] (L T c : ℝ) :=
  Nonempty (MarkLaw n M L T) ∧ ∀ w : MarkLaw n M L T, c * sigma n < w.jointMass

theorem tilt_main :
    ∀ᶠ n : ℕ in atTop, Even n →
      (∀ d ∈ Icc 1 (powerAt n tiltPower), d ∣ lawMod n tiltPower ∧ oneBandTest n tiltPower d) ∧
      ∀ p ∈ centralZone n,
        MustPair n (lawMod n tiltPower) (log p) (log (n-p:ℕ)) (3/5) ∧
        CanTune n (lawMod n tiltPower) (log p) (log (n-p:ℕ)) (oneBandTest n tiltPower) := by
  have ha : 0 < tiltPower := by linarith only [tilt_third]
  have hc : (1:ℝ) < 159/100 := by norm_num
  have hh : 159/100 < lawScale tiltPower := by rw [tilt_scale];norm_num
  filter_upwards [eventually_ge_atTop 1,tilt_data ha,law_ready ha hc hh,
    law_force tilt_edge.1 tilt_edge.2 (by norm_num) tilt_gap] with n hn hd hr hf ev
  refine ⟨fun d h => ⟨dvd_at (mem_Icc.mp h).1 (mem_Icc.mp h).2,
    band_one hn (mem_Icc.mp h).1 (mem_Icc.mp h).2⟩,?_⟩
  intro p hp
  refine ⟨hf ev p hp,?_⟩
  intro Z hz
  obtain ⟨hs,hw⟩ := hr ev
  have hi : Invisible n (lawMod n tiltPower) (oneBandTest n tiltPower)
      (tiltWeight n (tiltBand n tiltPower)) :=
    fun _ _ he ht f => tilt_unseen he (tiltBand_sub ..) ht (hd ev) f
  exact disjoint_interval hi (tilt_bounds (tiltBand_sub ..) (hd ev)) (hw p hp).1
    (hw p hp).2 hc.le ev ⟨hz.1,hz.2.trans hs⟩

#print axioms tilt_main

end ZwsAudit.PrimeMark
end
