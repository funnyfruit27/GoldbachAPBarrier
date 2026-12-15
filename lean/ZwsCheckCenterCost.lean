import ZwsCheckCenterExtension

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Center
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

open ZwsAudit.Cube (allowance item envelope period ampl ampl_pos period_pos item_nn allowance_nn)

lemma split_cost (n m : ℕ) (T : ℝ) :
    allowance n m T = sqrt T * allowance n m 1 := by
  rw [allowance,allowance,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [item,item,mul_one,Real.sqrt_mul (Cube.ampl_pos j).le]
  ring

lemma master_small (hn : 2 ≤ n) (hm : 1 < m) (hx : coordinate n m.minFac ≤ T)
    (hz : Z ≤ 1) :
    |Hinge.mark n (peak Z) m| ≤ price * sqrt T * allowance n m 1 := by
  rw [mul_assoc,← split_cost]
  exact master hn hm hx hz

lemma large_product (h : period j < T) (hx : T < coordinate n m.minFac) :
    radProd (envelope n j) m = (2:ℝ)^m.primeFactors.card := by
  rw [radProd,← prod_const]
  refine prod_congr rfl fun q hq => ?_
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  have ht : coordinate n m.minFac ≤ coordinate n q := by
    refine div_le_div_of_nonneg_right ?_ (Real.log_natCast_nonneg n)
    exact Real.log_le_log (by exact_mod_cast Nat.minFac_pos m)
      (Nat.cast_le.mpr (Nat.minFac_le_of_dvd hp.two_le hd))
  have h2 := (h.trans hx).trans_le ht
  rw [period,inv_lt_iff_one_lt_mul₀ (ampl_pos j)] at h2
  rw [mul_comm] at h2
  rw [Cube.envelope,min_eq_left]
  have h3 : 1 ≤ sqrt (ampl j * coordinate n q) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h2.le
  linarith

lemma count_paid (h : period j < T) (hj : j ≤ n) (hx : T < coordinate n m.minFac) :
    (2:ℝ)^m.primeFactors.card ≤ ampl j ^ 3 * allowance n m 1 := by
  have ha := ampl_pos j
  have hv : j ∈ range (n+2) := mem_range.mpr (by omega)
  have h1 := single_le_sum (f:=fun i => item n m i 1)
    (fun i _ => item_nn n m i 1) hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ampl j ^ 3))
  rw [item,large_product h hx,period,mul_one,← mul_assoc,← mul_assoc,← mul_pow,
    mul_inv_cancel₀ ha.ne',one_pow,one_mul]
  have h2 : 1 ≤ sqrt (ampl j) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (Cube.ampl_one j)
  exact le_mul_of_one_le_left (by positivity) h2

lemma choose_level (ht : 0 < T) : ∃ j, period j < T := by
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (2:ℝ)⁻¹ < 1)
  exact ⟨j,by simpa [period,ampl,inv_pow] using hj⟩

#print axioms split_cost
#print axioms master_small
#print axioms count_paid
#print axioms choose_level

end ZwsAudit.Center
end
