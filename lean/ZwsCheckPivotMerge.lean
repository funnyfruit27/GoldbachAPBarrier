import ZwsCheckPivotSplit

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Pivot
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem expanded (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ z) (hq : Q ≤ n)
    (hg : ∀ p ∈ U, Twins.both n z p) :
    ∑ p ∈ U, plain Q p ^ 2 ≤
      32 * capacityAt n / log z ^ 2 * (log n ^ 2 * gcdForm (coefAt z false) Q +
        gcdForm (coefAt z true) Q) + 40 * (z:ℝ)^4 * (Q:ℝ)^2 * log n ^ 2 := by
  refine (sum_le_sum fun _ hp => plain_major Q (hg _ hp)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left
      (all_sieve hn ev hz hq hg false) (by positivity : 0 ≤ 2 * log n ^ 2))
    (mul_le_mul_of_nonneg_left (all_sieve hn ev hz hq hg true)
      (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  simp only [halfFee,width,gainAt,Bool.false_eq_true,ite_false,ite_true,capacityAt]
  ring

lemma negligible (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ z) (hy : z^12 ≤ n) (hq : Q^4 ≤ n) :
    40 * (z:ℝ)^4 * (Q:ℝ)^2 * log n ^ 2 ≤ 40 * capacityAt n * (log n / log z)^2 := by
  have hl : 0 < log z := log_pos (by exact_mod_cast (by omega : 1 < z))
  have h1 : z^6 * Q^2 ≤ n := by
    refine le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by omega) ?_
    rw [mul_pow,← pow_mul,← pow_mul,sq n]
    exact Nat.mul_le_mul hy hq
  have h2 : (z:ℝ)^6 * (Q:ℝ)^2 ≤ capacityAt n := by
    refine le_trans (b:=(n:ℝ)) (by exact_mod_cast h1) ?_
    exact le_mul_of_one_le_left (by positivity) (sigma_ge hn ev)
  have h3 : (z:ℝ)^4 * (Q:ℝ)^2 * log z ^ 2 ≤ capacityAt n := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le (log_le_self (by positivity : (0:ℝ) ≤ z)) 2)
      (by positivity : 0 ≤ (z:ℝ)^4 * (Q:ℝ)^2)).trans ?_
    refine le_trans (le_of_eq ?_) h2
    ring
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 40)) (sq_nonneg (log n/log z)))
  field_simp

#print axioms expanded
#print axioms negligible

end ZwsAudit.Pivot
end
