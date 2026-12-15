import ZwsCheckTwinsLift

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
variable {a b c d e g k l m n p q r s i j u v w x y z h t D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket}

lemma weight_first (hp : 0 < p) (ht : p < n) (hy : z ≤ y) (s : ℕ) :
    duplex n p (spanCost y) * |duplex n p (packet (retain (later z y) s))| ≤
      duplex n p (spanCost z) := by
  exact (mul_le_mul_of_nonneg_left (duplex_bound
    (packet_bound (later_prime z y) (selected _ s)) n p) (over_nonneg ..)).trans_eq (band_price hp ht hy)

lemma weight_second (hp : 0 < p) (ht : p < n) (hy : z ≤ y) (s : ℕ) :
    duplex n p (spanCost y) *
      |(duplex n p (packet (retain (later z y) s)) - duplex n p (witness (later z y))) *
       duplex n p (survival z)| ≤
    if both n z p ∧ s < peak n p then 2 * duplex n p (spanCost z) else 0 := by
  split
  · rename_i hh
    rw [pass_present hh.1,mul_one,two_mul]
    refine (mul_le_mul_of_nonneg_left (abs_sub ..) (over_nonneg ..)).trans ?_
    rw [mul_add]
    refine add_le_add (weight_first hp ht hy s) ?_
    exact (mul_le_mul_of_nonneg_left (duplex_bound (witness_size (later z y)) n p)
      (over_nonneg ..)).trans_eq (band_price hp ht hy)
  rename_i hh
  rw [unchanged hp ht hy hh,abs_zero,mul_zero]

lemma triangle {w v a b x y : ℝ} (hw : 0 ≤ w) (hh : w * |a| ≤ v) :
    w * |a*x - b*y| ≤ v*|x-y| + w*|(a-b)*y| := by
  rw [show a*x-b*y = a*(x-y)+(a-b)*y by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) hw).trans ?_
  rw [mul_add,abs_mul a,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) le_rfl

theorem point_step (hp : 0 < p) (ht : p < n) (hy : z ≤ y) (s : ℕ)
    (ha : valid A (Cap.primesTo z)) :
    lossAt n y (glued (retain (later z y) s) A) p ≤ lossAt n z A p +
      if both n z p ∧ s < peak n p then 2 * largeFee n p else 0 := by
  rw [lossAt,lossAt,through ha y,true_through hy]
  set b := |baseValue n (standard n) p|
  have h1 := triangle (x:=duplex n p (packet A)) (b:=duplex n p (witness (later z y)))
    (y:=duplex n p (survival z)) (over_nonneg n p y) (weight_first hp ht hy s)
  have h2 := h1.trans (add_le_add le_rfl (weight_second hp ht hy s))
  have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (baseValue n (standard n) p))
  rw [mul_right_comm _ b,mul_right_comm (duplex n p (spanCost z)) b]
  rw [add_mul] at h3
  refine h3.trans (add_le_add le_rfl ?_)
  split
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (outer_bound n z p) (by norm_num)
  rw [zero_mul]

#print axioms weight_second
#print axioms point_step

end ZwsAudit.Twins
end
