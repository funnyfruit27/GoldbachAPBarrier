import ZwsCheckPrimeMarkTiltFactor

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

lemma tiltBand_factor (hn : 2 ≤ n) (ev : Even n) (ha : 0 < α)
    (hz : 4 ≤ powerAt n (α/2)) :
    Sieve.density (localMass n) (tiltBand n α) = unitCorr n α / unitCorr n (α/2) := by
  have h1 : powerAt n (α/2) ≤ powerAt n α :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by omega : 1 ≤ n) : (1:ℝ)≤n) (by linarith))
  have h2 := Nat.primesLE_mono h1
  have hs := zero_lt_one.trans_le (Zero.sigma_ge hn ev)
  have hl := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1:ℝ)<n)
  have hv : 0 < Sieve.density (localMass n) (Nat.primesLE (powerAt n (α/2))) :=
    Sieve.density_pos ev (fun _ h => (Nat.mem_primesLE.mp h).2)
  rw [← mul_div_mul_right _ _ hs.ne',
    unitCorr_exact (by omega) ev (hz.trans h1),unitCorr_exact (by omega) ev hz,
    mul_div_mul_left _ _ hl.ne',eq_div_iff hv.ne']
  exact prod_sdiff h2

lemma tiltBand_limit (ha : 0 < α) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → |Sieve.density (localMass n) (tiltBand n α) - 1/2| < ε := by
  have hh : 0 < α/2 := half_pos ha
  have hs : 0 < lawScale (α/2) := by unfold lawScale; positivity
  have ht := (unitCorr_tends ha).div (unitCorr_tends hh) hs.ne'
  rw [show lawScale α / lawScale (α/2) = 1/2 by unfold lawScale;field_simp] at ht
  filter_upwards [eventually_ge_atTop 2,power_ge hh 4,Metric.tendsto_nhds.mp ht ε he]
    with n hn hz hv ev
  rw [tiltBand_factor hn ev ha hz]
  rwa [Real.dist_eq] at hv

lemma tiltBand_sub (n : ℕ) (α : ℝ) :
    tiltBand n α ⊆ (lawMod n α).primeFactors := by
  rw [lawMod,fact_primes]
  exact sdiff_subset

lemma tiltBand_prime (hp : p ∈ tiltBand n α) :
    p.Prime ∧ (n:ℝ)^(α/2) < p ∧ p ≤ powerAt n α := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  obtain ⟨he,hh⟩ := Nat.mem_primesLE.mp h1
  have hv : powerAt n (α/2) < p := lt_of_not_ge (fun h => h2 (Nat.mem_primesLE.mpr ⟨h,hh⟩))
  exact ⟨hh,(Nat.floor_lt (by positivity : 0 ≤ (n:ℝ)^(α/2))).mp hv,he⟩

#print axioms tiltBand_factor
#print axioms tiltBand_limit
#print axioms tiltBand_sub
#print axioms tiltBand_prime

end ZwsAudit.PrimeMark
end
