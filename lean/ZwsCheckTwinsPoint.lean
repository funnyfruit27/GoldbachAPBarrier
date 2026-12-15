import ZwsCheckTwinsRad

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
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
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma radial (hn : 1 ≤ n) (hq : 1 ≤ Q) (hx : Q ≤ n)
    (hp : 1 ≤ p) (hu : p ≤ n) :
    |profile Q p| ≤ densityFee * envelope n * (4:ℝ)^num p := by
  have h1 := range_factor (rad_positive p) (Nat.zero_le Q) (env_nn n) (fun _ he => weight_prefix hn he hx)
  have hz : factor 0 (radical p) = 0 := by simp [factor,block]
  rw [hz,sub_zero,← rad_factor hp] at h1
  have h2 := range_factor (rad_positive p) (show Q ≤ 8*Q by omega) shell_nn (fun _ he => weight_strip he Q)
  rw [← rad_factor hp,← rad_factor hp] at h2
  have h3 := blend_ratio hn hq hx hu
  rw [profile,blend]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h4 : tau (radical p) ^ 2 ≤ (4:ℝ)^num p := by
    refine (pow_le_pow_left₀ (tau_nn _) (rad_tau hp) 2).trans_eq ?_
    rw [← pow_mul,mul_comm (num p),pow_mul]
    norm_num
  refine (add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) (mul_nonneg (sq_nonneg _) shell_nn))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (mul_nonneg densityFee_nn (env_nn n)))
  unfold densityFee
  exact le_of_eq (by ring)

def factorFee := densityFee * (1+Zero.cap) * 3

lemma fee_nonneg : 0 ≤ factorFee := by
  have := densityFee_nn
  have := Zero.cap_nn
  unfold factorFee
  positivity

lemma point_cost (hn : 4096 ≤ n) (hl : 1 ≤ log n) (hp : 0 < p) (ht : p ≤ n) :
    |baseValue n (standard n) p| ≤ factorFee * log n ^ 2 * (4:ℝ)^num p := by
  have hq : permitted n (standard n) := (standard_scale hn).ok
  have hv : 8 * standard n ≤ n := by
    have ht : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have ha : √(n:ℝ) ≤ (n:ℝ) := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
    exact Nat.cast_le.mp (hq.2.trans ha)
  have hu := radial (by omega : 1 ≤ n) hq.1 (by omega) hp ht
  have hd := densityFee_nn
  have he := Zero.cap_nn
  have hw := log_nn n
  rw [baseValue,abs_mul,abs_of_nonneg (log_nn _)]
  refine (mul_le_mul hu (log_order (Nat.sub_le n p)) (log_nn _) (by have := env_nn n;positivity)).trans ?_
  rw [envelope,factorFee]
  have hx : 2 + log n ≤ 3 * log n := by linarith only [hl]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1+Zero.cap)) hd)
    (by positivity : 0 ≤ (4:ℝ)^num p)) hw).trans_eq (by ring)

#print axioms radial
#print axioms point_cost

end ZwsAudit.Twins
end
