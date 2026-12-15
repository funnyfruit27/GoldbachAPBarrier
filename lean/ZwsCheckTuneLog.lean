import ZwsCheckTuneTail

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Tune
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem logs_small (j : ℕ) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * log n ^ j ≤ (n:ℝ)^ε := by
  have ho := (isLittleO_log_rpow_rpow_atTop (j:ℝ) he).tendsto_div_nhds_zero
  have ht := ((tendsto_const_nhds (x := C)).mul ho).eventually (gt_mem_nhds (by simp : C*0<1))
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually ht,
    eventually_ge_atTop (1:ℕ)] with n h hn
  change C*((Real.log n)^(j:ℝ)/(n:ℝ)^ε)<1 at h
  rw [Real.rpow_natCast,← mul_div_assoc,div_lt_one (by positivity)] at h
  exact h.le

theorem env_small (j : ℕ) (hc : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * envelope n ^ j ≤ (n:ℝ)^ε := by
  let K := (1+Zero.cap) * 3
  filter_upwards [logs_small j (C*K^j) he,logNatTop.eventually (eventually_ge_atTop 1)]
    with n hv hl
  have h : envelope n ≤ K * log n := by
    have := Zero.cap_nn
    calc
      _ ≤ (1+Zero.cap) * (3 * log n) := mul_le_mul_of_nonneg_left
        (by linarith only [hl]) (by positivity)
      _ = _ := by unfold K;ring
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (env_nn _) h j) hc).trans ?_
  rwa [mul_pow,← mul_assoc]

lemma env_one (n : ℕ) : 1 ≤ envelope n :=
  (le_add_of_nonneg_right (log_nn n)).trans (env_big n)

lemma fee_nn (n : ℕ) : 0 ≤ fee n := by
  have := env_nn n
  unfold fee toll
  positivity

lemma fee_bound (n : ℕ) : fee n ≤ 2500 * envelope n ^ 2 := by
  have h := pow_le_pow_right₀ (env_one n) (by decide : 1 ≤ 2)
  unfold fee toll
  nlinarith [sq_nonneg (envelope n)]

lemma ap_first (hc : 0 ≤ C) (Q : ℕ) (n : ℕ) :
    ((8*Q:ℕ):ℝ) * envelope n ^ 2 * (C * apErr n) ≤
      (8*C) * envelope n ^ 4 * (√(n:ℝ) * Q) := by
  have h1 : log n ≤ envelope n := (le_add_of_nonneg_left zero_le_one).trans (env_big n)
  have h2 : log n ^ 2 ≤ envelope n ^ 2 := pow_le_pow_left₀ (log_nn _) h1 2
  unfold apErr
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h2 (sqrt_nonneg _)) hc) (by positivity)).trans_eq
    (by push_cast;ring)

lemma crt_first (h : ((8*Q:ℕ):ℝ) ≤ √(n:ℝ)) :
    ((8*Q:ℕ):ℝ) * envelope n ^ 2 * (((8*Q:ℕ):ℝ) * envelope n ^ 2 * 2) ≤
      16 * envelope n ^ 4 * (√(n:ℝ) * Q) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (sq_nonneg (envelope n)))
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_eq ?_
  push_cast
  ring

#print axioms env_small
#print axioms fee_bound
#print axioms ap_first
#print axioms crt_first

end ZwsAudit.Tune
end
