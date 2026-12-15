import ZwsCheckStripMajor

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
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
open ZwsAudit.Twins
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma divisor_cap (n : ℕ) :
    ∑ d ∈ n.divisors, majorC d ≤ ∏ p ∈ n.primeFactors, Real.exp (budget p) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp,prod_singleton]
    exact factor_cap hp k
  | coprime a b ha hb h ia ib =>
    have h0 : majorC 0 = 0 := by simp [majorC]
    rw [over_divisors h0 majorC_one majorC_mul h,Nat.primeFactors_mul (by omega) (by omega),
      prod_union h.disjoint_primeFactors]
    exact mul_le_mul ia ib (sum_nonneg fun _ _ => majorC_nn _)
      (prod_nonneg fun _ _ => (Real.exp_pos _).le)

def reserve := Real.exp (∑' p, budget p)

lemma reserve_pos : 0 < reserve := Real.exp_pos _

theorem majorant (n : ℕ) : ∑ d ∈ n.divisors, majorC d ≤ reserve := by
  have hs : Summable budget := by
    unfold budget
    simpa only [← mul_div_assoc,mul_one] using
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (3/2:ℝ))).mul_left 4
  refine (divisor_cap n).trans ?_
  rw [← Real.exp_sum,reserve]
  exact Real.exp_le_exp.mpr (hs.sum_le_tsum _ (fun p _ => by unfold budget; positivity))

lemma major_scale (hd : 0 < d) : |signedC d| * (d:ℝ)^(1/4:ℝ) = majorC d := by
  have hh : 0 < (d:ℝ) := by positivity
  rw [signedC,majorC,abs_div,abs_of_pos hh]
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_assoc,← Real.rpow_add hh,show (1/4:ℝ) + 3/4 = 1 by norm_num,Real.rpow_one]
  exact div_mul_cancel₀ _ hh.ne'

#print axioms majorant
#print axioms major_scale

end ZwsAudit.Strip
end
