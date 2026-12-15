import ZwsCheckPrimeMarkFeatured
import ZwsCheckPrimeMarkClusterTotal

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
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

def covered (n l j h k u : ℕ) := ∑ b ∈ featured n l j h k, reward n l j h k u b
def granularError (n l j h k u : ℕ) := ∑ b ∈ featured n l j h k,
  |costAt n l j h k u b - reward n l j h k u b|

lemma match_cost (hk : 0 < k) (n l j h u : ℕ) :
    granularError n l j h k u ≤ totalDrift n l j h k := by
  refine le_trans ?_ (nonempty_bins n l j h k)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (featured_active hk n l j h)
    (fun b _ _ => abs_nonneg (loadAt n l h k (bin n l j) b)))
  exact le_of_eq (sum_congr rfl fun b _ => by rw [abs_sub_comm,cluster_partition])

lemma reward_pos (hy : 65536 ≤ cut n 6) (hj : 6 ≤ j) (hz : 1 ≤ cut n j)
    (hu : u ≤ 15*l) (h k : ℕ) (b : Signature) : 0 ≤ reward n l j h k u b :=
  sum_nonneg fun _ hp => (point_model hy hj hz hu (mem_filter.mp hp).1).1

lemma count_tagged (n l j h k u : ℕ) :
    covered n l j h k u =
      ∑ p ∈ (cluster n l j u).filter (fun p => tagged k (basket n l p h k)), modelValue n p := by
  unfold covered reward loadAt fiber
  rw [sum_fiberwise_eq_sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  rw [mem_filter,mem_filter,featured,mem_filter]
  exact and_congr_right fun hp => and_iff_right (enter_keys (cluster_sub n l j u hp) h k)

lemma shortfall (hy : 65536 ≤ cut n 6) (hj : 6 ≤ j) (hz : 1 ≤ cut n j)
    (hu : u ≤ 15*l) (hb : h+k ≤ l) :
    |covered n l j h k u - pickup n l j u| ≤ (skipped n l u).card * log n^2 := by
  let A := (cluster n l j u).filter (fun p => ¬ tagged k (basket n l p h k))
  have hh : covered n l j h k u + ∑ p ∈ A, modelValue n p = pickup n l j u := by
    rw [count_tagged]
    exact sum_filter_add_sum_filter_not ..
  rw [← hh,sub_add_cancel_left,abs_neg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (dull_sub hy hj hz hu hb))) (sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p hp => ?_)
  have hx := point_model hy hj hz hu (mem_filter.mp hp).1
  rw [abs_of_nonneg hx.1]
  exact hx.2.1

#print axioms match_cost
#print axioms reward_pos
#print axioms count_tagged
#print axioms shortfall

end ZwsAudit.PrimeMark
end
