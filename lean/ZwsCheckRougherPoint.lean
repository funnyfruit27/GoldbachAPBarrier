import ZwsCheckRougherFactor

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma log_env (n : ℕ) : log n ≤ envelope n :=
  (le_add_of_nonneg_left zero_le_one).trans (env_big n)

lemma blend_ratio (hn : 1 ≤ n) (hq : 1 ≤ Q) (hx : Q ≤ n) (hp : p ≤ n) :
    |(log p - levelSum Q) / gap Q| ≤ 16 * envelope n := by
  have hg : 0 < gap Q := lt_of_lt_of_le (by norm_num) (gap_lower hq)
  have hp' : log p ≤ envelope n := (log_order hp).trans (log_env n)
  have ht : |log p - levelSum Q| ≤ 2 * envelope n := by
    have h1 := log_nn p
    have h2 := level_nn Q
    have h3 := level_upper hn hx
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_div,abs_of_pos hg]
  exact (div_le_div₀ (mul_nonneg (by norm_num) (env_nn _)) ht
    (by norm_num : 0 < (1:ℝ)/8) (gap_lower hq)).trans_eq (by ring)

theorem point_profile (hn : 1 ≤ n) (hq : 1 ≤ Q) (hx : 8*Q ≤ n)
    (hp : 1 ≤ p) (hu : p ≤ n) :
    |profile Q p| ≤ 66 * envelope n ^ 3 * tau p := by
  have h1 := low_factor hn (show Q ≤ n by omega) hp
  have h2 := low_factor hn hx hp
  have h3 := blend_ratio hn hq (show Q ≤ n by omega) hu
  have h4 := (abs_sub ..).trans (add_le_add h2 h1)
  have ht := tau_nn p
  rw [profile,blend]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  refine (add_le_add h1 (mul_le_mul h4 h3 (abs_nonneg _) (by positivity))).trans ?_
  have h5 := mul_le_mul_of_nonneg_right (env_one n) (by positivity : 0 ≤ tau p * envelope n ^ 2)
  linarith only [h5]

#print axioms blend_ratio
#print axioms point_profile

end ZwsAudit.Rougher
end
