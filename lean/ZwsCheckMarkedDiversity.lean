import ZwsCheckMarkedGrain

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

def depth (n : ℕ) (δ : ℝ) := δ * log (log n) / log n

lemma depth_pos (hl : 1 < log n) (hd : 0 < δ) : 0 < depth n δ :=
  div_pos (mul_pos hd (Real.log_pos hl)) (zero_lt_one.trans hl)

lemma depth_eq (hn : 1 ≤ n) (hl : 1 < log n) (δ : ℝ) :
    (n:ℝ) ^ depth n δ = log n ^ δ := by
  have hp := zero_lt_one.trans hl
  rw [Real.rpow_def_of_pos (by positivity),Real.rpow_def_of_pos hp]
  congr 1
  unfold depth
  field_simp

lemma depth_fee (j : ℕ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, rangeLimit n j < r → 2 ≤ (r:ℝ) ^ depth n δ := by
  let s : ℝ := ((44 + 4*(2*j+91):ℕ):ℝ)
  have hs : 0 < s := by unfold s;positivity
  filter_upwards [eventually_ge_atTop 4096,logNatTop.eventually (eventually_gt_atTop 1),
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp logNatTop)).eventually
      (eventually_ge_atTop (8*s*log 2 / δ))] with n hn hl he r hr
  change 8*s*log 2 / δ ≤ log (log (log n)) at he
  have ht := (div_le_iff₀ hd).mp he
  have h1 : 0 < log n := zero_lt_one.trans hl
  have h2 : 0 < log (log n) := Real.log_pos hl
  have h3 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hp : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hr
  have hq := standard_log hn
  have hm := log_nn (standard n)
  have hf : exp (log (standard n) * log (log (log n)) / (s * log (log n))) ≤ r :=
    (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast Nat.succ_le_of_lt hr)
  rw [Real.rpow_def_of_pos (by positivity),← Real.log_le_iff_le_exp (by norm_num)]
  have hx := Real.log_le_log (Real.exp_pos _) hf
  rw [Real.log_exp] at hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (depth_pos hl hd).le)
  have hv := mul_le_mul_of_nonneg_left ht hm
  have hw := mul_le_mul_of_nonneg_left hq (mul_nonneg hs.le h3)
  unfold depth
  field_simp
  linarith only [hv,hw]

theorem divisor_rough (j : ℕ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 1 ≤ p → p ≤ n → beyond (rangeLimit n j) p →
      tau p ≤ log n ^ δ := by
  filter_upwards [depth_fee j hd,eventually_ge_atTop 1,logNatTop.eventually (eventually_gt_atTop 1)]
    with n he hn hl p hp hu hz
  refine (small_value (fun r _ hr => he r hr) hp hz).trans ?_
  rw [← depth_eq hn hl]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hu) (depth_pos hl hd).le

#print axioms depth_eq
#print axioms depth_fee
#print axioms divisor_rough

end ZwsAudit.Marked
end
