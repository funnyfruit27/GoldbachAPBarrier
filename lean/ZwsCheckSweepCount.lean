import ZwsCheckSweepSwing

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

def reversedAt (n i j D : ℕ) (c : Bool) := (rows n i j).filter (fun p =>
  interaction n D c p < -(floorLoss i * log n ^ 2))

def share (i : ℕ) := 1/(8*(factorCost i)^2)

lemma share_pos (i : ℕ) : 0 < share i := by
  have := cost_pos i
  unfold share
  positivity

lemma interaction_bound (hp : p ∈ rows n i j) (D : ℕ) (c : Bool) :
    |interaction n D c p| ≤ (factorCost i)^2 * log n ^ 2 := by
  have h1 : node n i p := node_at (full n) hp false
  have h2 := node_at (full n) hp c
  have ht := cost_pos i
  rw [interaction,abs_mul]
  exact (mul_le_mul (plain_cap h1 _) (plain_cap h2 _) (abs_nonneg _)
    (mul_nonneg ht.le (log_nn _))).trans_eq (by ring)

lemma reverse_sum (n i j D : ℕ) (c : Bool) :
    -complete n i j D c ≤
      (rows n i j).card * log n ^ 2 * floorLoss i +
      (reversedAt n i j D c).card * ((factorCost i)^2 * log n ^ 2) := by
  have h1 : (rows n i j).card * log n ^ 2 * floorLoss i =
      ∑ _ ∈ rows n i j, log n ^ 2 * floorLoss i := by
    rw [sum_const,nsmul_eq_mul,mul_assoc]
  have h2 : (reversedAt n i j D c).card * ((factorCost i)^2 * log n ^ 2) =
      ∑ p ∈ rows n i j, if interaction n D c p < -(floorLoss i * log n ^ 2)
        then (factorCost i)^2 * log n ^ 2 else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,reversedAt]
  rw [complete,dot,← sum_neg_distrib,h1,h2,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hh := floorLoss_pos i
  split
  · exact (neg_le_abs _).trans ((interaction_bound hp D c).trans
      (le_add_of_nonneg_left (by positivity)))
  rename_i h
  rw [add_zero]
  linarith only [le_of_not_gt h]

theorem many_reversals {c : Bool} (hi : 4 ≤ i) (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ cut n i)
    (hl : 0 < log n) (h : (1/4-1/16)*capacityAt n ≤ -complete n i j D c) :
    share i * capacityAt n / log n ^ 2 ≤ (reversedAt n i j D c).card := by
  have hp := floorLoss_pos i
  have hr := room_pos i
  have hb : (rows n i j).card * log n ^ 2 * floorLoss i ≤ capacityAt n / 64 := by
    refine (mul_le_mul_of_nonneg_right
      (kept_price (a:=start n) (b:=stop n) (j:=j) hi hn ev hz) hp.le).trans_eq ?_
    unfold floorLoss
    field_simp
  have hc := capacity_nonneg hn ev
  have hs := cost_pos i
  rw [share]
  field_simp
  linarith only [h,hb,hc,reverse_sum n i j D c]

#print axioms share_pos
#print axioms many_reversals

end ZwsAudit.Sweep
end
