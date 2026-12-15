import ZwsCheckPrimeMarkTriangle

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

lemma drop_two (ht : Y < t) (hs : s*t ≤ standard n) : r*s ≤ D := by
  have hr := (Nat.mul_le_mul_right t h3.lt.le).trans hs
  have hu := Nat.mul_le_mul hr hs
  rw [show r*t*(s*t) = t^2*(r*s) by ring] at hu
  have hy := z0.high.trans z0.first
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Y^2)
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht.le 2)).trans
    (hu.trans ((sq _).symm.le.trans z0.close))

lemma weak_negative (hr : r ≤ Y) (h : plain (standard n) p < 0) : multi Y D p ≤ 0 := by
  have hs : ¬ s*t ≤ standard n := fun ht => h.not_ge (h3.sign_cases.1 ht)
  have he : ¬ s*t ≤ D := fun ht => hs (ht.trans z0.bound)
  have hx := h3.gt
  have hy := (z0.high.trans z0.first)
  rw [h3.weight_read (by omega : 1 ≤ Y) z0.second z0.bound,
    ite_eq_left hr,ite_eq_right (show ¬(t ≤ Y ∧ s*t ≤ D) from fun hg => he hg.2)]
  split_ifs <;> first | omega | norm_num

lemma if_loss (hr : r ≤ Y)
    (h : multi Y D p * plain (standard n) p < 0) :
    t ≤ Y ∧ D < r*t ∧ s*t ≤ standard n ∧
      -(multi Y D p * plain (standard n) p) ≤ 2 * log p := by
  have hj : 0 < plain (standard n) p := by
    by_contra! hn
    rcases hn.eq_or_lt with hh|hh
    · rw [hh,mul_zero] at h
      exact h.false
    exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos (h3.weak_negative z0 hr hh) hn)
  have hn : multi Y D p < 0 := neg_of_mul_neg_left h hj.le
  obtain ⟨h1,h2,h4⟩ := h3.sign_cases.2 hj
  have h5 := h3.gt
  have ht := z0.high.trans z0.first
  have he : ¬(t ≤ Y ∧ r*s*t ≤ D) := fun hb => h2.not_ge (hb.2.trans z0.bound)
  have hrw := h3.weight_read (by omega : 1 ≤ Y) z0.second z0.bound
  rw [ite_eq_left hr,ite_eq_right he] at hrw
  have hu : t ≤ Y := by
    by_contra! hh
    have hs := h3.drop_two z0 hh h1
    rw [hrw] at hn
    split_ifs at hn <;> first | omega | norm_num at hn
  have ha : s ≤ Y := h5.le.trans hu
  rw [ite_eq_left ha,ite_eq_left hu] at hrw
  have hw : D < r*t := by
    by_contra! hh
    have hh1 := (Nat.mul_le_mul_left r h5.le).trans hh
    rw [hrw,ite_eq_left (And.intro ha hh1),ite_eq_left (And.intro hu hh)] at hn
    split at hn <;> norm_num at hn
  have hv : -2 ≤ multi Y D p := by
    rw [hrw]
    split_ifs <;> norm_num
  refine ⟨hu,hw,h1,?_⟩
  linarith only [mul_le_mul_of_nonneg_right hv hj.le,h4]

end Triad

#print axioms Triad.drop_two
#print axioms Triad.weak_negative
#print axioms Triad.if_loss

end ZwsAudit.PrimeMark
end
