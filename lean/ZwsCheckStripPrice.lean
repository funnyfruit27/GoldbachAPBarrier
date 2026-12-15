import ZwsCheckStripSimple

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

def floorLoss (i : ℕ) := 1 / (64 * room i)

lemma floorLoss_pos (i : ℕ) : 0 < floorLoss i := by
  have := room_pos i
  unfold floorLoss
  positivity

def adverse (n i j : ℕ) := (kept n i j (start n) (stop n)).filter (fun p =>
  profile (standard n) p < -(2 * floorLoss i * log n))

lemma outside (hp : p ∈ kept n i j (start n) (stop n) \ adverse n i j) :
    -baseValue n (standard n) p ≤ 2 * floorLoss i * log n ^ 2 := by
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hp
  have hh : -profile (standard n) p ≤ 2*floorLoss i*log n := by
    apply neg_le.mp
    exact le_of_not_gt fun t => hb (mem_filter.mpr ⟨ha,t⟩)
  have hc := floorLoss_pos i
  have hl := log_nn n
  rw [baseValue,← neg_mul,sq,← mul_assoc]
  exact mul_le_mul hh (log_order (Nat.sub_le n p)) (log_nn _) (by positivity)

lemma trim_charge (hi : 4 ≤ i) (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ cut n i)
    (j : ℕ) :
    -Twins.total n (kept n i j (start n) (stop n)) ≤
      -Twins.total n (adverse n i j) + capacityAt n / 32 := by
  let W := kept n i j (start n) (stop n)
  have hx : adverse n i j ⊆ W := filter_subset ..
  have hu : (W \ adverse n i j).card * log n^2 ≤ room i * capacityAt n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (sq_nonneg _)).trans
      (kept_price hi hn ev hz)
  have hc : -(Twins.total n W - Twins.total n (adverse n i j)) ≤ capacityAt n / 32 := by
    rw [Twins.total,Twins.total,← sum_sdiff_eq_sub hx,← sum_neg_distrib]
    refine (sum_le_sum fun _ hp => outside hp).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_left_comm]
    have ht := floorLoss_pos i
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*floorLoss i)).trans_eq ?_
    have h1 := room_pos i
    unfold floorLoss
    field_simp
    ring
  change -Twins.total n W ≤ _
  linarith only [hc]

#print axioms trim_charge

end ZwsAudit.Strip
end
