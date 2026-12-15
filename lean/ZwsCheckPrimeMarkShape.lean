import ZwsCheckPrimeMarkThin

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

def slope : ℝ := 1024/207

lemma slope_pos : 0 < slope := by norm_num [slope]

lemma slope_le : slope ≤ 5 := by norm_num [slope]

lemma slope_error {x : ℝ} (hw : 0 < Z) (hz : Z ≤ 1/64) (hx : |x-9/32| ≤ Z) :
    |1/(1-x)-slope*x| ≤ 40*Z*x := by
  have hl : 1/4 ≤ x := by linarith only [abs_le.mp hx,hz]
  have hu : x ≤ 3/8 := by linarith only [abs_le.mp hx,hz]
  have hd : 0 < 1-x := by linarith only [hu]
  have ht : |1-x-9/32| ≤ 1 := by rw [abs_le];constructor <;> linarith only [hl,hu]
  have hp : |1-slope*x*(1-x)| ≤ 5*Z := by
    rw [show 1-slope*x*(1-x) = -slope*(x-9/32)*(1-x-9/32) by unfold slope;ring,
      abs_mul,abs_mul,abs_neg,abs_of_pos slope_pos]
    exact (mul_le_mul (mul_le_mul slope_le hx (abs_nonneg _) (by norm_num))
      ht (abs_nonneg _) (by positivity)).trans (by simp)
  rw [show 1/(1-x)-slope*x = (1-slope*x*(1-x))/(1-x) by field_simp,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  have hb := mul_le_mul hl (show 1/2 ≤ 1-x by linarith only [hu]) (by norm_num)
    (by linarith only [hl])
  exact hp.trans (by linarith only [mul_le_mul_of_nonneg_left hb hw.le])

lemma log_band_range (hv : 6 ≤ v) (hn : 1 ≤ n) (hz : 2 ≤ cut n v)
    (hl : 0 < log n) (hm : 18*log 2 ≤ widthAt v * log n) (hr : r ∈ firstBand n v) :
    |log r / log n - 9/32| ≤ widthAt v := by
  obtain ⟨_,ha,hb⟩ := in_first.mp hr
  have hy : 2 ≤ cut n 6 := hz.trans (cut_dec n hv)
  have ht := cut_accuracy hn hy
  norm_num [widthAt] at ht
  have ht' := (cut_accuracy hn hz).1
  have h1 := log_order ha.le
  have h2 := log_order hb
  have h3 : 0 < startAt n := pow_pos (by omega : 0 < cut n 6) _
  dsimp only [startAt] at h1
  rw [Nat.cast_pow,log_pow] at h1
  dsimp only at h2
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),startAt,Nat.cast_pow,log_pow] at h2
  push_cast at h1 h2
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hl,div_le_iff₀ hl]
  constructor <;> linarith only [h1,h2,ht,ht',hm]

#print axioms slope_pos
#print axioms slope_le
#print axioms slope_error
#print axioms log_band_range

end ZwsAudit.PrimeMark
end
