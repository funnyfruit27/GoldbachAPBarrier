import ZwsCheckPrimeMarkRamHarmonic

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

local notation "τ" => Rougher.tau

lemma large_gcd (hp : p.Prime) (hr : 0 < r) :
    (p*r).gcd n ≤ p.gcd n * r.gcd n := by
  have hx := Nat.gcd_pos_of_pos_left n hr
  by_cases hh : p ∣ n
  · rw [Nat.gcd_eq_left hh,← Nat.gcd_mul_left]
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp.pos hr))
      (Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans (dvd_mul_left ..)))
  have hv := hp.coprime_iff_not_dvd.mpr hh
  rw [hv.gcd_eq_one,one_mul]
  have hc := hv.of_dvd_right (Nat.gcd_dvd_right (p*r) n)
  exact Nat.le_of_dvd hx (Nat.dvd_gcd
    (hc.symm.dvd_of_dvd_mul_left (Nat.gcd_dvd_left ..)) (Nat.gcd_dvd_right ..))

lemma loss_peel (hp : p.Prime) (hr : 0 < r) (n s : ℕ) :
    ramLoss n s (p*r) ≤ ramLoss n s p * ramLoss n s r := by
  rw [ramLoss,ramLoss,ramLoss,div_mul_div_comm,Nat.cast_mul,mul_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [mul_mul_mul_comm,← mul_pow,← Nat.cast_mul]
  exact mul_le_mul (pow_le_pow_left₀ (tau_nn _) (tau_mul _ _) _)
    (Nat.cast_le.mpr (large_gcd hp hr)) (Nat.cast_nonneg _) (pow_nonneg
      (mul_nonneg (tau_nn _) (tau_nn _)) _)

lemma prime_price (hp : p.Prime) (n s : ℕ) :
    ramLoss n s p ≤ (2:ℝ)^s * (sparseCharge n p * (p:ℝ)⁻¹) := by
  have ht : τ p = 2 := by rw [Rougher.tau,hp.divisors,card_pair hp.one_lt.ne];norm_num
  have hh : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [ramLoss,ht,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc : (p.gcd n:ℝ) / p ≤ sparseCharge n p := by
    unfold sparseCharge divides
    by_cases h : p ∣ n
    · rw [ite_eq_left h,Nat.gcd_eq_left h,div_self hh.ne']
      exact le_add_of_nonneg_right (by positivity)
    rw [ite_eq_right h,(hp.coprime_iff_not_dvd.mpr h).gcd_eq_one,Nat.cast_one,zero_add]
    exact div_le_div_of_nonneg_right (by norm_num) hh.le
  rw [sq,div_mul_eq_div_div,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hc hh.le

lemma large_prime_total (hn : 1 ≤ n) (s z : ℕ) :
    (z:ℝ) * ∑ p ∈ outerPrimes z n, ramLoss n s p ≤ 2^s * (4*envelope n) := by
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum fun p hp => prime_price (mem_filter.mp hp).2.2 n s) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (outerPrimes_decay hn le_rfl z) (by positivity)

#print axioms large_gcd
#print axioms loss_peel
#print axioms prime_price
#print axioms large_prime_total

end ZwsAudit.PrimeMark
end
