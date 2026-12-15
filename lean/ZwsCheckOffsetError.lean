import ZwsCheckOffsetSetup
import ZwsCheckHingeBudget

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Offset
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma cheap (hn : 72 ≤ n) (hl : 1 ≤ log n) : 1 ≤ apErr n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hn') (one_le_pow₀ hl)

theorem cost_upper {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ r ∈ active n,
      (r:ℝ)*depth n * log n * ((K+2)*apErr n) ≤ (n:ℝ)/90000 := by
  filter_upwards [Hinge.slow (90000*(K+2)) 3
    (show 0 < 1-(124956/250000+1/2:ℝ) by norm_num),eventually_gt_atTop 0] with n hs hn r hr
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := log_natCast_nonneg n
  have hh := mul_le_mul_of_nonneg_right hs (show 0 ≤ (n:ℝ)^(124956/250000+1/2:ℝ) by positivity)
  rw [← rpow_add hn',sub_add_cancel,rpow_one,rpow_add hn',← sqrt_eq_rpow] at hh
  have ht : 0 ≤ (K+2)*apErr n := by unfold apErr;positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (depth_product hn hr) hl) ht).trans ?_
  unfold apErr
  linarith only [hh]

theorem total_error {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ r ∈ active n,
      (r:ℝ)*log n * (depth n * (K*apErr n) + sigma n * (depth n * 2)) ≤
        1/10000 * bench n := by
  filter_upwards [cost_upper hk,eventually_ge_atTop 72,logNatTop.eventually_ge_atTop 1]
    with n h hn hl ev r hr
  have hs := sigma_ge (by omega : 2 ≤ n) ev
  have he := cheap hn hl
  have hd : 0 ≤ depth n := by unfold depth Sieve.level;positivity
  have hh := mul_le_mul_of_nonneg_left (h r hr) (zero_le_one.trans hs)
  have hp : 0 ≤ (r:ℝ)*log n*depth n := by have := zero_le_one.trans hl;positivity
  have h1 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
    (mul_nonneg hk (zero_le_one.trans he)) hs) hp
  have h2 := mul_le_mul_of_nonneg_left he (mul_nonneg hp (zero_le_one.trans hs))
  linarith only [hh,h1,h2,Hinge.sigma_budget hn ev]

#print axioms cost_upper
#print axioms total_error

end ZwsAudit.Offset
end
