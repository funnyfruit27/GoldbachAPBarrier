import ZwsCheckPrimeMarkGuardSum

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

variable [NeZero M] {𝒟 : ℕ → Prop}

lemma guardSave_eq (ev : Even n) (α δ : ℝ) :
    guardSave n α δ = reducibleDensity n (lawMod n α) * beamHeight n (lawMod n α) (powerAt n δ) := by
  rw [guardSave,beamHeight,reducibleDensity,lawMod,fact_primes]
  exact hitCDF_height _ (fun p hp =>
    lt_of_le_of_lt (Sieve.mass_bounds ev (Nat.mem_primesLE.mp hp).2).2.1 (by norm_num)) _

lemma spot_value (n : ℕ) (M : ℕ) [NeZero M] (L T : ℝ) :
    spotCount n M * (L*T) / M =
      (L*unitFraction M) * (T*unitFraction M) * pairFactor n M := by
  have hp := fraction_pos (NeZero.pos M)
  have h : spotCount n M / (M:ℝ) = unitFraction M * reducibleDensity n M := joint_flags n M
  rw [mul_div_right_comm,h,pairFactor]
  field_simp

lemma ShortLaw.fraction (w : ShortLaw n M L T 𝒟) (hl : 1 ≤ L*unitFraction M)
    (ht : 1 ≤ T*unitFraction M)
    (hp : 0 ≤ C) (hc : C*spotCount n M ≤ ∑ x, w.both x) (ev : Even n) :
    C * pairFactor n M ≤ w.jointMass := by
  have h0 := fraction_pos (NeZero.pos M)
  have hv : 0 < L := pos_of_mul_pos_left (zero_lt_one.trans_le hl) h0.le
  have hw : 0 < T := pos_of_mul_pos_left (zero_lt_one.trans_le ht) h0.le
  have hs := one_le_mul_of_one_le_of_one_le hl ht
  rw [ShortLaw.joint,← sum_mul]
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (mul_nonneg hv.le hw.le)) (Nat.cast_nonneg M))
  rw [mul_assoc,mul_div_assoc,spot_value]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (factor_pos ev (NeZero.pos M)).le hs) hp

theorem guard_strength (ev : Even n) (hr : 1 ≤ R)
    (ht : ∀ d, 1 ≤ d → d ≤ R*R → 𝒟 d) (w : ShortLaw n M L T 𝒟)
    (hl : 1 ≤ L*unitFraction M) (hu : 1 ≤ T*unitFraction M)
    (hc : 0 ≤ C)
    (hh : 2-(L*unitFraction M)⁻¹-(T*unitFraction M)⁻¹ ≤
      (1-C)*(reducibleDensity n M * beamHeight n M R)) :
    C * pairFactor n M ≤ w.jointMass := by
  apply w.fraction hl hu hc _ ev
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (beam_floor ev hr M))
  have hv := complement_finite ev hr ht w
  rw [spots_eq] at hv ⊢
  linarith only [hv,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg M.totient)]

#print axioms guardSave_eq
#print axioms spot_value
#print axioms ShortLaw.fraction
#print axioms guard_strength

end ZwsAudit.PrimeMark
end
