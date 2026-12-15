import ZwsCheckPrimeMarkJump
import ZwsCheckPrimeMarkSpike

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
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

namespace Triad
variable (h3 : Triad (standard n) p r s t) (z0 : PairRange n Y D E)
include h3 z0

lemma found (ht : t ≤ Y) (ha : D < r*t) (hb : s*t ≤ standard n) :
    1 ≤ spike n D E p := by
  have hr := h3.lt
  have hs := h3.gt
  have hx := (Nat.mul_le_mul_right t hr.le).trans hb
  have h1 : E < r := by
    by_contra! he
    rw [mul_comm] at ha
    exact ha.not_ge ((Nat.mul_le_mul ht he).trans z0.space)
  have h2 := ha.trans_le (Nat.mul_le_mul_right t hr.le)
  have h3t : cut n 6 < t := by
    by_contra! he
    exact ha.not_ge ((Nat.mul_le_mul ((hr.trans hs).le.trans he) he).trans
      (by rw [← sq];exact z0.largeSquare))
  have h4 : (r*s*t)^2 ≤ n := by
    have hq : (standard n)^4 ≤ n := by rw [std_cut];exact (brackets n 2).1
    have h5 := (Nat.mul_le_mul_left r hs.le).trans hx
    have he := Nat.mul_le_mul (Nat.mul_le_mul h5 hx) hb
    rw [show r*s*(r*t)*(s*t) = (r*s*t)^2 by ring,
      show standard n * standard n * standard n = (standard n)^3 by ring] at he
    exact he.trans ((Nat.pow_le_pow_right (standard_upper z0.large).2
      (by decide : 3 ≤ 4)).trans hq)
  have hr1 : cut n 6 ≤ standard n := cut_dec n (by decide : 2 ≤ 6) |>.trans_eq (std_cut n).symm
  refine spike_major (t:=t) (r:=r) (s:=s) (in_later.mpr ⟨h3.third,h3t,h3.small⟩)
    ((link_iff h3.third.pos).mpr ⟨h3.first,h1,?_,?_⟩)
    ((link_iff h3.third.pos).mpr ⟨h3.second,h1.trans hr,?_,?_⟩)
    ⟨h4,h3.divisor,h3.cofactor hr1⟩
  · rw [mul_comm]; exact ha
  · rw [mul_comm]; exact hx
  · rw [mul_comm]; exact h2
  rw [mul_comm]; exact hb

lemma loss_bound (hz : ¬ beyond Y p) (hu : p ≤ n) :
    -incomeAt n Y D p ≤ 2 * (spike n D E p * log n ^ 2) := by
  have hy : r ≤ Y := by
    by_contra! h
    refine hz (fun q hq hd => ?_)
    by_contra! hh
    have hv := (small_mem h3.pos).mpr ⟨hq,hd,hh.trans (z0.second.trans z0.bound)⟩
    rw [h3.all,mem_insert,mem_insert,mem_singleton] at hv
    have h1 := h3.lt
    have h2 := h3.gt
    omega
  rw [incomeAt,modelValue,← mul_assoc,← neg_mul]
  have he := log_nn n
  have hc := log_nn (n-p)
  by_cases hh : multi Y D p * plain (standard n) p < 0
  · obtain ⟨h1,h2,h4,h5⟩ := h3.if_loss z0 hy hh
    have hw := h3.found z0 h1 h2 h4
    have hx := h5.trans (mul_le_mul_of_nonneg_left (log_order hu) (by norm_num : (0:ℝ) ≤ 2))
    have ht := mul_le_mul hx (log_order (Nat.sub_le n p)) hc (by positivity)
    linarith only [ht,mul_le_mul_of_nonneg_right hw (sq_nonneg (log n))]
  exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_not_gt hh)) hc).trans
    (mul_nonneg (by norm_num) (mul_nonneg (spike_nn ..) (sq_nonneg _)))

end Triad

#print axioms Triad.found
#print axioms Triad.loss_bound

end ZwsAudit.PrimeMark
end
