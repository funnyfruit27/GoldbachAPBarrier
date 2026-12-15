import ZwsCheckPrimeMarkGuardCDF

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

variable {P : Finset ℕ} {f g : ℕ → ℝ}

lemma hitCDF_bounds (h : saneHit P f) (z a : ℕ) :
    0 ≤ hitCDF P f z a ∧ hitCDF P f z a ≤ 1 := by
  induction P using Finset.induction_on generalizing a with
  | empty => rw [hitCDF_base];split <;> norm_num
  | @insert p P hp ih =>
    have hh := h.mono (subset_insert p P)
    have hw := h p (mem_insert_self _ _)
    rw [hitCDF_step hp]
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw.2) (ih hh a).1)
        (mul_nonneg hw.1 (ih hh (a*p)).1)
    linarith only [mul_le_mul_of_nonneg_left (ih hh a).2 (sub_nonneg.mpr hw.2),
      mul_le_mul_of_nonneg_left (ih hh (a*p)).2 hw.1]

lemma cdf_cheap_step {A B C D u v e k : ℝ}
    (hv : 0 ≤ v ∧ v ≤ 1) (he : 0 ≤ e) (h : u ≤ v + e)
    (ha : A ≤ C+k) (hb : B ≤ D+k)
    (hc : C ≤ 1) (hd : 0 ≤ D) (hm : D ≤ C) :
    (1-v)*A+v*B ≤ (1-u)*C+u*D+(e+k) := by
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hv.2),
    mul_le_mul_of_nonneg_left hb hv.1,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hm),
    mul_le_mul_of_nonneg_left hc he,mul_nonneg he hd]

lemma cdf_force_step {A B C D u v k : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (ha : A ≤ D+k) (hb : B ≤ A) (hm : D ≤ C) :
    (1-v)*A+v*B ≤ (1-u)*C+u*D+k := by
  linarith only [ha,mul_le_mul_of_nonneg_left hb hv.1,
    mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hu.2)]

#print axioms hitCDF_bounds
#print axioms cdf_cheap_step
#print axioms cdf_force_step

end ZwsAudit.PrimeMark
end
