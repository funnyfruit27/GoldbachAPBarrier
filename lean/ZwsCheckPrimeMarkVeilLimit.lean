import ZwsCheckPrimeMarkVeilShelf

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

lemma ring_scale_step (ha : 0 < α) (ht : 0 < θ) (i : ℕ) :
    lawScale (ringLayer α θ i)/lawScale (ringLayer α θ (i+1)) = θ := by
  have h := ringLayer_pos ha ht i
  unfold lawScale
  rw [ringLayer_next]
  field_simp

lemma ring_base (ha : 0 < α) (ht : 0 < θ) (hv : θ < 1) (i : ℕ) :
    Tendsto (fun n : ℕ => Sieve.base (ringBand n α θ i)) atTop (𝓝 θ) := by
  have hh : 0 < lawScale (ringLayer α θ (i+1)) := div_pos (by positivity) (ringLayer_pos ha ht _)
  have hx := (scaled_unit_limit (ringLayer_pos ha ht i)).div
    (scaled_unit_limit (ringLayer_pos ha ht (i+1))) hh.ne'
  change Tendsto _ _ (𝓝 (lawScale _ / lawScale _)) at hx
  rw [ring_scale_step ha ht] at hx
  refine hx.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hl := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1:ℝ)<n)
  have h0 := (fraction_pos (law_pos n (ringLayer α θ (i+1)))).ne'
  have hs := Nat.primesLE_mono (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n) : (1:ℝ)≤n)
      (ringLayer_anti ha ht hv (Nat.le_succ i))))
  simp only [Pi.div_apply]
  rw [mul_div_mul_left _ _ hl.ne',div_eq_iff h0,lawMod,lawMod,fact_fraction,fact_fraction]
  exact (prod_sdiff hs).symm

lemma ring_unit_eq (hn : 2 ≤ n) (ev : Even n) (ha : 0 < α) (ht : 0 < θ) (hv : θ < 1)
    (hz : 4 ≤ powerAt n (ringLayer α θ (i+1))) :
    Sieve.density (localMass n) (ringBand n α θ i) =
      unitCorr n (ringLayer α θ i) / unitCorr n (ringLayer α θ (i+1)) := by
  have h1 : powerAt n (ringLayer α θ (i+1)) ≤ powerAt n (ringLayer α θ i) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by omega : 1 ≤ n) : (1:ℝ)≤n) (ringLayer_anti ha ht hv (Nat.le_succ i)))
  have h2 := Nat.primesLE_mono h1
  have hs := zero_lt_one.trans_le (Zero.sigma_ge hn ev)
  have hl := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1:ℝ)<n)
  have hw : 0 < Sieve.density (localMass n) (Nat.primesLE (powerAt n (ringLayer α θ (i+1)))) :=
    Sieve.density_pos ev (fun _ h => (Nat.mem_primesLE.mp h).2)
  rw [← mul_div_mul_right _ _ hs.ne',
    unitCorr_exact (by omega) ev (hz.trans h1),unitCorr_exact (by omega) ev hz,
    mul_div_mul_left _ _ hl.ne',eq_div_iff hw.ne']
  exact prod_sdiff h2

#print axioms ring_scale_step
#print axioms ring_base
#print axioms ring_unit_eq

end ZwsAudit.PrimeMark
end
