import ZwsCheckPrimeMarkPulseScale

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

/-- Arbitrarily close to 3 exp(-γ)/4 from below, all the single-modulus tests
    coexist with complete avoidance. In the same large residue space,
    imposing the full conditional marginals forces positive overlap. -/
theorem wave_main (hb : β < waveEdge) :
    ∃ α : ℝ, β < α ∧ α < waveEdge ∧ ∃ m : ℕ, ∀ᶠ n : ℕ in atTop, Even n →
      (∀ d ∈ Icc 1 (powerAt n β), d ∣ lawMod n α ∧ Misses n α m d) ∧
      ∀ p ∈ centralZone n,
        MustPair n (lawMod n α) (log p) (log (n-p:ℕ)) (16/25) ∧
        CanTune n (lawMod n α) (log p) (log (n-p:ℕ)) (Misses n α m) := by
  obtain ⟨α,h1,h2⟩ := exists_between (max_lt hb wave_edge.1)
  obtain ⟨hb',ha⟩ := max_lt_iff.mp h1
  have hp : 0 < α := by linarith only [tilt_third,ha]
  obtain ⟨m,hm⟩ := layer_exists hb'
  obtain ⟨hs,_,hz⟩ := wave_ready ha h2
  obtain ⟨C,hc,ht⟩ := exists_between hs
  have hg : 1 < C := by linarith
  refine ⟨α,hb',h2,m,?_⟩
  filter_upwards [eventually_ge_atTop 2,wave_bias_bound hp m hc,law_ready hp hg ht,
    law_force (tilt_edge.1.trans ha) (h2.trans wave_edge.2) (by norm_num) hz]
    with n hn hd hr hf ev
  have hw : powerAt n β ≤ powerAt n α := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n) : (1:ℝ)≤n) hb'.le)
  refine ⟨fun d h => ⟨dvd_at (mem_Icc.mp h).1 ((mem_Icc.mp h).2.trans hw),
    pulseBand_miss hn hp hm (mem_Icc.mp h).1 (mem_Icc.mp h).2⟩,?_⟩
  intro p h
  refine ⟨hf ev p h,?_⟩
  intro Z hZ
  obtain ⟨hh,hw'⟩ := hr ev
  exact disjoint_interval (wave_hidden (by omega) hp m) (hd ev)
    (hw' p h).1 (hw' p h).2 hg.le ev ⟨hZ.1,hZ.2.trans hh⟩

#print axioms wave_main

end ZwsAudit.PrimeMark
end
