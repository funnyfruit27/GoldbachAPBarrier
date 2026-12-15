import ZwsCheckPrimeMarkMeterRows
import ZwsCheckPrimeMarkMeter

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

lemma large_depth_error (_hc : 0 ≤ C) (hy : 1 ≤ y) (hm : y^64 ≤ n) (hr : r ≤ y^19)
    (hz : z ≤ y) (hl : 2*C*log n^3 ≤ y) :
    (r:ℝ) * ((z:ℕ):ℝ) * (2*C*apErr n) * log n ≤ n := by
  have hx : r*z*y ≤ y^21 := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul hr hz)).trans_eq ?_
    rw [← pow_succ,← pow_succ]
  have hq : (r:ℝ)*z*y ≤ Real.sqrt (n:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast ((Nat.pow_le_pow_left hx 2).trans (by
      rw [← pow_mul];exact (Nat.pow_le_pow_right hy (by decide)).trans hm))
  have hp : (r:ℝ) * ((z:ℕ):ℝ) * (2*C*log n^3) ≤ √n := by
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (r:ℝ)*((z:ℕ):ℝ))).trans ?_
    exact hq
  have ht := mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg n)
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at ht
  exact le_trans (le_of_eq (by unfold apErr;ring)) ht


lemma error_charge (hg : 0 ≤ C) (hy : 1 ≤ cut n 6) (hn : 2 ≤ n) (ev : Even n)
    (hu : r ≤ cut n 6^19) (hz : z ≤ cut n 6)
    (hl : 2*(2^i*C)*log n^3 ≤ cut n 6) :
    (r:ℝ)*log n*((z:ℝ)*(2*C*apErr n)) ≤ capacityAt n/2^i := by
  have hs := large_depth_error (mul_nonneg (by positivity) hg) hy
    (brackets n 6).1 hu hz hl
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^i)]
  exact (le_trans (le_of_eq (by ring)) hs).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg n) (sigma_ge hn ev))

lemma width_charge (hn : 2 ≤ n) (ev : Even n) (hy : 1 ≤ cut n 6)
    (hu : r ≤ cut n 6^19) (hf : fullScale n i ≤ C * 2^i * sigma n)
    (hl : 4*C*2^(2*i) ≤ (cut n 6:ℝ)) :
    4*r*fullScale n i ≤ capacityAt n/2^i := by
  have hh : (r:ℝ)*cut n 6 ≤ n := by
    exact_mod_cast ((Nat.mul_le_mul_right _ hu).trans (by
      rw [← pow_succ]
      exact (Nat.pow_le_pow_right hy (by decide : 19+1 ≤ (2:ℕ)^6)).trans (brackets n 6).1))
  have ht := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r)
  have he := mul_le_mul_of_nonneg_right (ht.trans hh) (zero_le_one.trans (sigma_ge hn ev))
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^i)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf
    (by positivity : 0 ≤ 4*(r:ℝ))) (by positivity : 0 ≤ (2:ℝ)^i)).trans ?_
  rw [two_mul i,pow_add] at he
  unfold capacityAt
  linarith only [he]

lemma sieve_charge (ev : Even n) (ha : T ≤ n) (hf : fullScale n i ≤ C * 2^i * sigma n) :
    2*Sieve.budget i*(T*fullScale n i) ≤ (2*exp 32*C) * capacityAt n / 2^i := by
  have hh := (mul_le_mul_of_nonneg_right ha
    (mul_nonneg (log_nn n) (localFactor_pos ev i).le))
  have he := hh.trans (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left he (by unfold Sieve.budget;positivity :
    0 ≤ 2*Sieve.budget i)).trans_eq ?_
  rw [Sieve.budget,two_mul i,pow_add,capacityAt]
  field_simp

#print axioms large_depth_error
#print axioms error_charge
#print axioms width_charge
#print axioms sieve_charge

end ZwsAudit.PrimeMark
end
