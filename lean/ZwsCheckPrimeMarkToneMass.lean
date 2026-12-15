import ZwsCheckPrimeMarkToneWindow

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

structure ToneRoom (U : Finset ℕ) (Q r a b : ℕ) : Prop where
  hq : 2 ≤ Q
  hr : 1 ≤ r
  room : Ico a (a+b+r*(4*Q)) ⊆ U

def ripple (Q r a b p : ℕ) : ℝ := softWindow (4*Q) b r a p * slowCos Q p

lemma ripple_bound (hq : 0 < Q) (r a b p : ℕ) :
    |ripple Q r a b p| ≤ 1 := by
  have hh := soft_bounds (show 0 < 4*Q by omega) b r a p
  rw [ripple,abs_mul,abs_of_nonneg hh.1]
  exact (mul_le_of_le_one_right hh.1 (slowCos_bound Q p)).trans hh.2

lemma ToneRoom.mass (h : ToneRoom U Q r a b) :
    (∑ p ∈ U, softWindow (4*Q) b r a p) = (b:ℝ) := by
  have hk : 0 < 4*Q := by have := h.hq;omega
  have he := soft_sum h.room (fun _ => 1)
  simp only [mul_one,tone_const hk,sum_const,card_range,nsmul_eq_mul] at he
  exact_mod_cast he

lemma ToneRoom.zero (h : ToneRoom U Q r a b) (d : ℕ) (hd : 0 < d) (ht : d ≤ Q) :
    (∑ p ∈ U, softWindow (4*Q) b r a p * ((slowRoot Q ^ d) ^ p).re) = 0 := by
  have hz : (slowRoot Q ^ d) ^ (4*Q) = 1 := by
    rw [←pow_mul,mul_comm,pow_mul,slow_cycle (hd.trans_le ht),one_pow]
  have he := soft_sum h.room (fun p => (slowRoot Q ^ d)^p)
  simp only [tone_vanish hz (slow_ne hd ht) h.hr,sum_const_zero] at he
  simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.zero_re] using congrArg Complex.re he

theorem ToneRoom.center (h : ToneRoom U Q r a b) :
    (∑ p ∈ U, ripple Q r a b p) = 0 := by
  simpa only [ripple,slowCos,pow_one] using h.zero 1 (by decide) (by have := h.hq;omega)

theorem ToneRoom.signal (h : ToneRoom U Q r a b) :
    (∑ p ∈ U, ripple Q r a b p * slowCos Q p) = (b:ℝ)/2 := by
  simp only [ripple,mul_assoc,←sq,slowCos_sq,←mul_div_assoc,mul_add,mul_one,←sum_div,
    sum_add_distrib,h.mass,h.zero 2 (by decide) h.hq,add_zero]

#print axioms ripple_bound
#print axioms ToneRoom.mass
#print axioms ToneRoom.zero
#print axioms ToneRoom.center
#print axioms ToneRoom.signal

end ZwsAudit.PrimeMark
end
