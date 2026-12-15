import ZwsCheckPrimeMarkPolarActual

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

def MixRoom (α : ℝ) (A B : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Even n →
    ∃ (s : Finset ℕ) (d e : ℕ → ℕ) (c : ℕ → ℝ), MixSpace n α s d e ∧
      ∑ i ∈ s, c i = 1 ∧ (∑ i ∈ s, |c i|) ≤ log n ^ B ∧
      δ * logUnit n A < mixExcess n s d e c

theorem mix_mass (g : Global) (ha : 0 ≤ α) (hb : α < 1/4) (A B : ℕ) :
    MixRoom α A B ↔ MassRoom A := by
  constructor <;> rintro ⟨δ,hδ,h⟩ <;> refine ⟨δ/2,half_pos hδ,?_⟩
  · filter_upwards [mix_rate (ι:=ℕ) g hb A B (half_pos hδ),h] with n hr hs ev
    obtain ⟨s,d,e,c,h1,h2,h3,h4⟩ := hs ev
    linarith only [h4,(abs_le.mp (hr ev s d e h1 c h2 h3)).2]
  filter_upwards [mix_rate (ι:=ℕ) g hb A B (half_pos hδ),h,eventually_ge_atTop 1,
    logNatTop.eventually (eventually_ge_atTop 1)] with n hr hs hn hl ev
  have hm : MixSpace n α {0} (fun _ : ℕ => 1) (fun _ => 1) :=
    fun _ _ => ⟨mem_Icc.mpr ⟨le_rfl,power_one hn ha⟩,mem_Icc.mpr ⟨le_rfl,power_one hn ha⟩⟩
  have h1 : (∑ _i ∈ ({0} : Finset ℕ), (1:ℝ)) = 1 := by simp
  have h2 : (∑ _i ∈ ({0} : Finset ℕ), |(1:ℝ)|) ≤ log n ^ B := by
    simpa only [sum_singleton,abs_one] using (one_le_pow₀ hl : 1 ≤ log n ^ B)
  refine ⟨_,_,_,fun _ => 1,hm,h1,h2,?_⟩
  linarith only [hs ev,(abs_le.mp (hr ev _ _ _ hm (fun _ => 1) h1 h2)).1]

theorem mix_count (g : Global) (ha : 0 ≤ α) (hb : α < 1/4) (B : ℕ) :
    MixRoom α 2 B ↔ CountRoom := (mix_mass g ha hb 2 B).trans mass_iff_count

theorem via_mix (g : Global) (ha : 0 ≤ α) (hb : α < 1/4) (h : MixRoom α A B) :
    Sieve.Original :=
  via_moving g ((moving_iff_true g A).mpr ((mix_mass g ha hb A B).mp h))

#print axioms mix_mass
#print axioms mix_count
#print axioms via_mix

end ZwsAudit.PrimeMark
end
