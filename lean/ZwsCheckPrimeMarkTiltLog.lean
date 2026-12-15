import ZwsCheckPrimeMarkTiltPreserve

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

lemma log_slice (hl : 0 ≤ L) (hu : L ≤ 1/100) :
    99/100 * (-log (1-L)) ≤ L ∧ L ≤ -log (1-L) := by
  have hs : 0 < 1-L := by linarith
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at hh
  have ht := Real.log_le_sub_one_of_pos hs
  have hx := mul_le_mul_of_nonneg_left hh hs.le
  rw [mul_sub,mul_inv_cancel₀ hs.ne'] at hx
  refine ⟨?_,by linarith⟩
  exact (mul_le_mul_of_nonneg_right (by linarith : (99:ℝ)/100 ≤ 1-L)
    (by linarith : 0 ≤ -log (1-L))).trans (by linarith only [hx])

lemma log_half_slice (hl : 499/1000 ≤ L) (hu : L ≤ 501/1000) :
    69/100 ≤ -log L ∧ -log L ≤ 1 := by
  have hs : 0 < L := by linarith
  have hx := Real.log_le_sub_one_of_pos (by positivity : 0 < 2*L)
  have hy := Real.log_le_sub_one_of_pos (by positivity : 0 < (2*L)⁻¹)
  rw [Real.log_inv] at hy
  have hb : (2*L)⁻¹ ≤ 101/100 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  rw [Real.log_mul (by norm_num) hs.ne'] at hx hy
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

lemma tilt_sum {f : ℕ → ℝ} (hb : ∀ p ∈ U, 0 ≤ f p ∧ f p ≤ 1/100)
    (hh : |Sieve.density f U - 1/2| < 1/1000) :
    17/25 ≤ (∑ p ∈ U, f p) ∧ (∑ p ∈ U, f p) ≤ 1 := by
  have ht := abs_lt.mp hh
  have h1 := log_half_slice (by linarith : 499/1000 ≤ Sieve.density f U) (by linarith)
  have hp (p) (h : p ∈ U) : 1-f p ≠ 0 := by linarith [(hb p h).2]
  rw [Sieve.density,Real.log_prod hp,← sum_neg_distrib] at h1
  have h2 (p) (h : p ∈ U) := log_slice (hb p h).1 (hb p h).2
  have h3 := sum_le_sum fun p h => (h2 p h).1
  rw [← mul_sum] at h3
  exact ⟨by linarith only [h1.1,h3],(sum_le_sum (fun p h => (h2 p h).2)).trans h1.2⟩

#print axioms log_slice
#print axioms log_half_slice
#print axioms tilt_sum

end ZwsAudit.PrimeMark
end
