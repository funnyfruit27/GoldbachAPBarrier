import ZwsCheckPrimeMarkPolarEnergy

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

variable {ι : Type}

def mixExcess (n : ℕ) (s : Finset ι) (d e : ι → ℕ) (c : ι → ℝ) :=
  mixEnergy n s d e c - quadEval s c (mixModel n d e 0) - limitMass n

theorem mix_deficit (g : Global) (h0 : 0 ≤ α) (ha : α < 1/4) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ (s : Finset ι) (d e : ι → ℕ), MixSpace n α s d e →
      ∀ c : ι → ℝ, (2 * capacityAt n + n*centralMass n) * (∑ i ∈ s, c i)^2 ≤
        mixEnergy n s d e c + ε * logUnit n A * (∑ i ∈ s, |c i|)^2 := by
  filter_upwards [mix_energy_rate (ι:=ι) g ha A he,mix_null (ι:=ι) h0 ha]
    with n ht hu ev s d e hs c
  have hh := (abs_le.mp (ht ev s d e hs c)).1
  have hl := (hu ev s d e hs).1 c
  have hv := mix_translate s d e n c (n*centralMass n) 0
  rw [sub_zero] at hv
  linarith only [hh,hl,hv]

theorem mix_actual (g : Global) (h0 : 0 ≤ α) (ha : α < 1/4) (hc : 0 < C)
    (hb : (C+1)*α < 1) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ (s : Finset ι) (d e : ι → ℕ), MixSpace n α s d e →
      ∀ c : ι → ℝ, ∑ i ∈ s, c i = 1 → (∑ i ∈ s, |c i|) ≤ log n ^ B →
        (C^2-1)/4*capacityAt n + n*centralMass n < mixEnergy n s d e c := by
  obtain ⟨V,h1,h2,h3⟩ := slope_extra hc hb
  have ht : 0 < (V^2-C^2)/8 := by linarith only [h2]
  filter_upwards [mix_model_lower (ι:=ι) h0 ha (hc.trans h1) h3,
    mix_stable (ι:=ι) g ha 0 B ht,eventually_ge_atTop 2,
    logNatTop.eventually (eventually_gt_atTop 0)] with n hl hh hn hv ev s d e hs c hu hw
  have h4 := hl ev s d e hs c (n*centralMass n)
  rw [hu,one_pow,mul_one] at h4
  have h5 := (abs_le.mp (hh ev s d e hs c hw)).1
  have h6 := mul_pos ht (logUnit_pos hn ev hv 0)
  rw [logUnit,pow_zero,div_one] at h5 h6
  linarith only [h4,h5,h6]

theorem mix_rate (g : Global) (ha : α < 1/4) (A B : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ (s : Finset ι) (d e : ι → ℕ), MixSpace n α s d e →
      ∀ c : ι → ℝ, ∑ i ∈ s, c i = 1 → (∑ i ∈ s, |c i|) ≤ log n ^ B →
      |mixExcess n s d e c - trueExcess n| ≤ ε * logUnit n A := by
  filter_upwards [mix_stable (ι:=ι) g ha A B he] with n ht ev s d e hs c hh hc
  have hx := ht ev s d e hs c hc
  rw [mix_signal hh] at hx
  rw [mixExcess,trueExcess,sub_sub_sub_cancel_right,sub_sub]
  exact hx

#print axioms mix_deficit
#print axioms mix_actual
#print axioms mix_rate

end ZwsAudit.PrimeMark
end
