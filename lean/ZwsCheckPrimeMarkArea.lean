import ZwsCheckPrimeMarkGarden
import ZwsCheckPrimeMarkPlot

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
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

lemma harvest_error (_hc : 0 ≤ C) (hy : 1 ≤ y) (hm : y^64 ≤ n) (hr : r ≤ y^19)
    (hz : z^130 ≤ y) (hl : 2*C*log n^3 ≤ y) :
    (r:ℝ) * ((z^130:ℕ):ℝ) * (2*C*apErr n) * log n ≤ n := by
  have hx : r*z^130*y ≤ y^21 := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul hr hz)).trans_eq ?_
    rw [← pow_succ,← pow_succ]
  have hq : (r:ℝ)*z^130*y ≤ Real.sqrt (n:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast ((Nat.pow_le_pow_left hx 2).trans (by
      rw [← pow_mul];exact (Nat.pow_le_pow_right hy (by decide)).trans hm))
  have hp : (r:ℝ) * ((z^130:ℕ):ℝ) * (2*C*log n^3) ≤ √n := by
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (r:ℝ)*((z^130:ℕ):ℝ))).trans ?_
    simpa only [Nat.cast_pow] using hq
  have ht := mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg n)
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at ht
  exact le_trans (le_of_eq (by unfold apErr;ring)) ht

lemma one_grower (hg : GoodTheta C) (hc : 0 ≤ C)
    (hy : 65536 ≤ cut n 6) (hi : 14 ≤ i) (hz : 2 ≤ cut n i)
    (hne : 2 ≤ n) (hn : 1 ≤ log n) (ev : Even n)
    (hl : 2*C*log n^3 ≤ cut n 6)
    (hd : 32 ≤ δ)
    (hf : δ * sigma n ≤ log n * Sieve.density (localMass n) (head (cut n i)))
    (hr : r ∈ growers n) :
    δ * capacityAt n * (r:ℝ)⁻¹ ≤
      32 * (crop n r (cut n i)).card * log n^2 := by
  obtain ⟨hp,ht,_,hu,hb⟩ := grower_scale (j:=6) hy le_rfl hr
  obtain ⟨ha,hab,hb',hw⟩ := division_plot hp hb
  have hv := (zsmall hi hz).trans_lt ht
  have hs := semi_sift hg hc hn ev hp (hp.two_le.trans ha) hab hb' hz hv (hv.le.trans ha)
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hp.pos
  have hl0 := Real.log_natCast_nonneg n
  have h1 := harvest_error (n:=n) hc (by omega : 1 ≤ cut n 6) (brackets n 6).1 hu (zsmall hi hz) hl
  have h2 := mul_le_mul_of_nonneg_right hs (mul_nonneg hr0.le hl0)
  have h3 := mul_le_mul_of_nonneg_right hf
    (by positivity : 0 ≤ ((Ioc (start n/r) (stop n/r)).card:ℝ)*r)
  have he : (n:ℝ) ≤ 8*((Ioc (start n/r) (stop n/r)).card:ℝ)*r := by exact_mod_cast hw
  have hsg := sigma_ge hne ev
  have h4 := mul_le_mul_of_nonneg_left he
    (mul_nonneg (by linarith : 0 ≤ δ) (zero_le_one.trans hsg))
  have h5 := mul_le_mul hd (le_mul_of_one_le_left (Nat.cast_nonneg n) hsg)
     (Nat.cast_nonneg n) (by linarith : 0 ≤ δ)
  rw [← div_eq_mul_inv,div_le_iff₀ hr0,capacityAt,crop]
  linarith only [h1,h2,h3,h4,h5]

#print axioms harvest_error
#print axioms one_grower

end ZwsAudit.PrimeMark
end
