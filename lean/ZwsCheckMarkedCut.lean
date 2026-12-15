import ZwsCheckMarkedSquare

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open ZwsAudit.Rougher
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma log_power_ready (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B * (log (log n))^2 ≤ log 2 * log n := by
  have h := (isLittleO_log_rpow_rpow_atTop (↑(2:ℕ):ℝ)
    (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have ht := ((tendsto_const_nhds (x:=B)).mul h).eventually
    (gt_mem_nhds (show B*0 < log 2 by rw [mul_zero]; exact Real.log_pos (by norm_num)))
  filter_upwards [logNatTop.eventually ht,logNatTop.eventually (eventually_gt_atTop 0)]
    with n hn hl
  change B * (log (log n) ^ (↑(2:ℕ):ℝ) / (log n) ^ (1:ℝ)) < log 2 at hn
  rw [Real.rpow_natCast,Real.rpow_one,← mul_div_assoc,div_lt_iff₀ hl] at hn
  exact hn.le

theorem range_lower (j : ℕ) (C B : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * log n ^ B ≤ rangeLimit n j := by
  filter_upwards [depth_fee j zero_lt_one,log_power_ready (1+B),
    logNatTop.eventually (eventually_gt_atTop 1),
    logNatTop.eventually (eventually_ge_atTop (2*C)),
    (Real.tendsto_log_atTop.comp logNatTop).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 4096] with n hv hh hl hc ht hn
  let r := rangeLimit n j + 1
  have h1 : (0:ℝ) < r := by unfold r;positivity
  have h2 : 1 ≤ rangeLimit n j := (allowed hn ht (2*j+91)).1
  have h3 : (r:ℝ) ≤ 2 * (rangeLimit n j:ℝ) := by
    exact_mod_cast (show r ≤ 2 * rangeLimit n j by unfold r;omega)
  have hr := hv r (Nat.lt_succ_self _)
  rw [Real.rpow_def_of_pos h1,← Real.log_le_iff_le_exp (by norm_num),depth,one_mul,
      ← mul_div_assoc,le_div_iff₀ (zero_lt_one.trans hl)] at hr
  have hx := hh.trans hr
  rw [sq,← mul_assoc] at hx
  have hb := le_of_mul_le_mul_right hx (Real.log_pos hl)
  have hy := zero_lt_one.trans hl
  have h4 : log n ^ (1+B:ℝ) ≤ r := by
    rw [Real.rpow_def_of_pos hy,← exp_log h1,exp_le_exp,mul_comm]
    exact hb
  rw [Real.rpow_add hy,Real.rpow_one] at h4
  linarith only [h4,h3,mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hy.le B)]

#print axioms log_power_ready
#print axioms range_lower

end ZwsAudit.Marked
end
