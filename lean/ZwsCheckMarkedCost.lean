import ZwsCheckMarkedDiversity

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

lemma constant_log (K : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, K ≤ log n ^ δ := by
  exact (tendsto_rpow_atTop hd |>.comp logNatTop).eventually (eventually_ge_atTop K)

lemma price_fixed (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, densityFee * envelope n ≤ log n ^ (1+δ:ℝ) := by
  filter_upwards [constant_log (densityFee * (1+Zero.cap) * 3) hd,
    logNatTop.eventually (eventually_ge_atTop 1)] with n hh hl
  have h1 := densityFee_nn
  have h2 := Zero.cap_nn
  have hx := zero_lt_one.trans_le hl
  rw [Real.rpow_add hx,Real.rpow_one,envelope]
  calc
    _ ≤ densityFee * ((1+Zero.cap) * (3 * log n)) := by
      gcongr
      linarith only [hl]
    _ = log n * (densityFee * (1+Zero.cap) * 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh hx.le

lemma priced (j : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p, 1 ≤ p → p ≤ n → beyond (rangeLimit n j) p →
    |baseValue n (standard n) p| ≤ log n ^ (2+ε:ℝ) := by
  have hd : 0 < ε/3 := by positivity
  filter_upwards [price_fixed hd,divisor_rough j hd,eventually_ge_atTop 4096,
    logNatTop.eventually (eventually_gt_atTop 1)] with n hv hdv hn hl p hp hu hz
  have hq : permitted n (standard n) := (standard_scale hn).ok
  have hx := zero_lt_one.trans hl
  have ht : 8 * standard n ≤ n := by
    have ht : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have ha : √(n:ℝ) ≤ (n:ℝ) := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith⟩
    exact Nat.cast_le.mp (hq.2.trans ha)
  have hh := precise_profile (by omega : 1 ≤ n) hq.1 (by omega) hp hu
  have h1 := mul_le_mul hv (pow_le_pow_left₀ (tau_nn _) (hdv p hp hu hz) 2)
    (sq_nonneg _) (by positivity)
  rw [baseValue,abs_mul,abs_of_nonneg (log_nn _)]
  refine (mul_le_mul (hh.trans h1) (log_order (Nat.sub_le n p)) (log_nn _) (by positivity)).trans_eq ?_
  rw [sq,← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add_one hx.ne']
  ring_nf

#print axioms constant_log
#print axioms price_fixed
#print axioms priced

end ZwsAudit.Marked
end
