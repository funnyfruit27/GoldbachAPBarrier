import ZwsCheckRougherDivisible

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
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

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def adverse (n a b Q M : ℕ) :=
  ((arena n a b).filter (fun p => (n-p).Coprime M)).filter
    (fun p => profile Q p < 0)

theorem adverse_sum (n a b Q M : ℕ) :
    -roughCorrelation n a b Q M ≤
      -(∑ p ∈ adverse n a b Q M, baseValue n Q p) := by
  apply neg_le_neg
  rw [adverse,sum_filter]
  refine sum_le_sum fun p _ => ?_
  rw [baseValue]
  split
  · exact le_rfl
  rename_i h
  exact mul_nonneg (le_of_not_gt h) (log_nn _)

lemma room_large (hn : 72 ≤ n) (hl : 64 ≤ log n) (hh : mass ≤ log n) (ev : Even n)
    (hj : 1 ≤ j) :
    n * sigma n / 8 + (limitMass n + 2 * allowance n j) ≤ opportunity n (start n) (stop n) := by
  have hk : log n ≤ (ZwsAudit.k n:ℝ) := by
    rw [ZwsAudit.k,Nat.cast_max]
    apply le_max_of_le_right
    nlinarith only [Nat.lt_floor_add_one (log n ^ 2),hl]
  have hp : 0 < (ZwsAudit.k n:ℝ) := by linarith
  have h1 := sigma_ge (by omega : 2 ≤ n) ev
  have hs : 0 ≤ sigma n := zero_le_one.trans h1
  have ht : ZwsAudit.threshold n ≤ sigma n / 32 := by
    rw [ZwsAudit.threshold,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right (hh.trans hk) hs]
  have hu : 64 ≤ log n ^ j := by
    refine hl.trans ?_
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ log n) hj
  have hv : allowance n j ≤ (n:ℝ) / 64 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) hu
  have hw : (n:ℝ) ≤ 5 * length (start n) (stop n) := by
    rw [Tune.length,Nat.card_Ioc]
    exact_mod_cast (show n ≤ 5 * (stop n - start n) by unfold Coupled.stop Coupled.start;omega)
  unfold opportunity limitMass
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n),hv,
    mul_le_mul_of_nonneg_right hw hs,le_mul_of_one_le_right (Nat.cast_nonneg n) h1,
    show (0:ℝ) ≤ n by positivity]

lemma budget_forced (g : Global) (hj : 1 ≤ j) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
    ∀ z, useful n j z → ∀ U, tiny z U →
    n * sigma n / 8 ≤ -roughCorrelation n (start n) (stop n) (standard n) (modulus U) := by
  filter_upwards [all_subsets g j,eventually_ge_atTop 72,
    logNatTop.eventually (eventually_ge_atTop 64),logNatTop.eventually (eventually_ge_atTop mass)]
    with n h hn hl hh ev hm z hz U hu
  have he := (abs_le.mp (h ev z hz U hu _ _ (full n))).1
  rw [total_pair (by omega),assessment] at he
  have hy : n * centralMass n ≤ limitMass n := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)
  linarith only [he,hy,room_large hn hl hh ev hj]

#print axioms room_large
#print axioms budget_forced

end ZwsAudit.Rougher
end
