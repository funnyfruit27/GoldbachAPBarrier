import ZwsCheckMarkedShort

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

lemma factor_rows (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∑ d ∈ q.divisors, weight q d * (if d ∣ p then 1 else 0)) =
    ∑ e ∈ p.divisors, if e ∣ q then weight q e else 0 := by
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext
  simp [Nat.mem_divisors,show q ≠ 0 by omega,show p ≠ 0 by omega,and_comm]

lemma piece_factor (hp : 1 ≤ p) (hxy : X ≤ Y) :
    factor Y p - factor X p =
    ∑ e ∈ p.divisors, ∑ q ∈ short e X Y, weight q e := by
  have he : Icc 1 Y \ Icc 1 X = Ioc X Y := by
    ext;rw [Finset.mem_sdiff,mem_Icc,mem_Icc,mem_Ioc];omega
  have hh : Icc 1 X ⊆ Icc 1 Y := Icc_subset_Icc le_rfl hxy
  rw [factor,factor,block,block,← sum_sdiff_eq_sub hh,he]
  simp only [short,sum_filter]
  rw [sum_comm (s:=p.divisors)]
  refine sum_congr rfl fun q hq => factor_rows hp (by have := mem_Ioc.mp hq;omega)

theorem range_factor (hp : 1 ≤ p) (hxy : X ≤ Y) (hc : 0 ≤ C)
    (h : ∀ e, 1 ≤ e → ∑ q ∈ short e X Y, |weight q e| ≤ tau e * C) :
    |factor Y p - factor X p| ≤ tau p ^ 2 * C := by
  rw [piece_factor hp hxy]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_dvd_price p) hc)
  rw [sum_mul]
  exact sum_le_sum fun e he => (abs_sum_le_sum_abs _ _).trans (h e (Nat.pos_of_mem_divisors he))

def densityFee := 1+16*shellFee

lemma densityFee_nn : 0 ≤ densityFee :=
  add_nonneg zero_le_one (mul_nonneg (by norm_num) shell_nn)

theorem precise_profile (hn : 1 ≤ n) (hq : 1 ≤ Q) (hx : Q ≤ n)
    (hp : 1 ≤ p) (hu : p ≤ n) :
    |profile Q p| ≤ densityFee * envelope n * tau p ^ 2 := by
  have h1 := range_factor hp (Nat.zero_le Q) (env_nn n) (fun _ he => weight_prefix hn he hx)
  have hz : factor 0 p = 0 := by simp [factor,block]
  rw [hz,sub_zero] at h1
  have h2 := range_factor hp (show Q ≤ 8*Q by omega) shell_nn (fun _ he => weight_strip he Q)
  have h3 := blend_ratio hn hq hx hu
  rw [profile,blend]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) (mul_nonneg (sq_nonneg _) shell_nn))).trans_eq ?_
  unfold densityFee
  ring

#print axioms piece_factor
#print axioms range_factor
#print axioms precise_profile

end ZwsAudit.Marked
end
