import ZwsCheckPrimeMarkShape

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

lemma linear_row (hv : 6 ≤ v) (hn : 1 ≤ n) (hz : 2 ≤ cut n v)
    (hl : 0 < log n) (hm : 18*log 2 ≤ widthAt v * log n) (hr : r ∈ firstBand n v) :
    |log n * (tilted n r/r) - slope*Abel.primeWeight r| ≤
      40 * widthAt v * Abel.primeWeight r := by
  have hh := log_band_range hv hn hz hl hm hr
  have hx := slope_error (width_pos v) (width_le hv) hh
  have hp : (0:ℝ) < r := by exact_mod_cast (in_first.mp hr).1.pos
  have he : 1/(1-log r/log n) = tilted n r := by
    rw [tilted,show 1-log r/log n = (log n-log r)/log n by field_simp,one_div,inv_div]
  rw [he] at hx
  have hs := mul_le_mul_of_nonneg_left hx (div_nonneg hl.le hp.le)
  rw [← abs_of_pos (div_pos hl hp),← abs_mul] at hs
  rw [abs_of_pos (div_pos hl hp)] at hs
  unfold Abel.primeWeight
  convert hs using 1
  · congr 1
    field_simp
  field_simp

lemma linear_band (hv : 6 ≤ v) (hn : 1 ≤ n) (hz : 2 ≤ cut n v)
    (hl : 0 < log n) (hm : 18*log 2 ≤ widthAt v * log n) :
    |log n * tiltMass n (firstBand n v) - slope*logBand n v| ≤
      40 * widthAt v * logBand n v := by
  rw [tiltMass,logBand,mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun r hr => linear_row hv hn hz hl hm hr)

lemma mass_bound (hw : 0 < Z) (hz : Z ≤ 1/64) (hl : 0 < L)
    (hb : |T-Z*L| ≤ Z^2*L) (hm : |L*C - slope*T| ≤ 40*Z*T) :
    |C - slope*Z| ≤ 100*Z^2 ∧ C ≤ 8*Z := by
  have hs : Z^2 ≤ 1/64*Z := by simpa [pow_two] using mul_le_mul_of_nonneg_right hz hw.le
  have ht : T ≤ 2*Z*L := by
    linarith only [abs_le.mp hb,mul_le_mul_of_nonneg_right hs hl.le,mul_pos hw hl]
  have hh : |C - slope*Z| ≤ 100*Z^2 := by
    apply le_of_mul_le_mul_left _ hl
    rw [← abs_of_pos hl,← abs_mul,abs_of_pos hl,mul_sub,mul_left_comm L slope]
    rw [mul_comm L Z]
    refine (abs_sub_le _ (slope*T) _).trans ?_
    rw [← mul_sub,abs_mul,abs_of_pos slope_pos]
    have ha := mul_le_mul slope_le hb (abs_nonneg _) (by norm_num)
    linarith only [ha,hm,mul_le_mul_of_nonneg_left ht hw.le,mul_pos (sq_pos_of_pos hw) hl]
  exact ⟨hh,by linarith only [abs_le.mp hh,hs,mul_le_mul_of_nonneg_right slope_le hw.le,hw]⟩

#print axioms linear_row
#print axioms linear_band
#print axioms mass_bound

end ZwsAudit.PrimeMark
end
