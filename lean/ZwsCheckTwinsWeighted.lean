import ZwsCheckTwinsHalfset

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

lemma price_sets (W : Finset ℕ) (B : ℝ) :
    ∑ V ∈ W.powerset, (B^2)^V.card / (modulus V:ℝ) = eulerCost W B := by
  rw [eulerCost,prod_one_add]
  refine sum_congr rfl fun V _ => ?_
  rw [prod_div_distrib,prod_const,modulus,Nat.cast_prod]

theorem weighted (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ z) (hy : z^12 ≤ n)
    (hg : ∀ p ∈ U, both n z p) (hw : ∀ q ∈ W, Nat.Prime q) {B : ℝ} (hb : 1 ≤ B) :
    ∑ p ∈ U, B ^ (hits W p).card ≤ B * (scale n z * eulerCost W B) := by
  have hc := scale_nonneg hn ev z
  refine (sum_le_sum fun p hp => one_sample hw (hg p hp).1 (hg p hp).2.1.le hb).trans ?_
  rw [← mul_sum,sum_comm]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hb)
  rw [← price_sets, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show lightsets n W ⊆ W.powerset from filter_subset _ _) ?_)
  · refine sum_le_sum fun V hV => ?_
    have hv := mem_powerset.mp (mem_filter.mp hV).1
    have hp : 1 ≤ modulus V := mod_pos (fun q hq => hw q (hv hq))
    have hu := discount hn ev hz hy hg hp (mem_filter.mp hV).2
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (B^2)^V.card)).trans_eq (by ring)
  intros
  positivity

#print axioms price_sets
#print axioms weighted

end ZwsAudit.Twins
end
