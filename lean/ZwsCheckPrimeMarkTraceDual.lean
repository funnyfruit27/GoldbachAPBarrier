import ZwsCheckPrimeMarkTracePrime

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

/-- Pairing any weight with the reflected true prime weight, using the actual interval. -/
def reflectedValue (n : ℕ) (w : ℕ → ℝ) := ∑ p ∈ central n, w p * ZwsAudit.theta (n-p)

def reflectSeq (n : ℕ) (w : ℕ → ℝ) (p : ℕ) := w (n-p)

def frameAt (n : ℕ) := Frame n (Coupled.start n) (Coupled.stop n)

lemma frame_reflect (h : frameAt n) (w : ℕ → ℝ) :
    (∑ p ∈ central n, w (n-p)) = ∑ p ∈ central n, w p := by
  have hn := h.large
  rw [Coupled.central_eq (by omega : 1 ≤ n),Coupled.reflect h,
    reverse_left (by omega),reverse_right (by omega)]

lemma flip_table (h : frameAt n) (w : ℕ → ℝ) (y : ZMod q) :
    gridResidue n (reflectSeq n w) y = gridResidue n w ((n:ZMod q)-y) := by
  rw [gridResidue,gridResidue,←frame_reflect h
    (fun p => if (p:ZMod q) = (n:ZMod q)-y then w p else 0)]
  refine sum_congr rfl fun p hp => ?_
  have hn := h.large
  rw [Coupled.central_eq (by omega : 1 ≤ n)] at hp
  have hl := (zone_pair hp).1
  have he : ((n-p:ℕ):ZMod q) = (n:ZMod q)-y ↔ (p:ZMod q)=y := by
    rw [Nat.cast_sub hl,sub_right_inj]
  simp only [reflectSeq,he]

lemma flip_value (h : frameAt n) (w : ℕ → ℝ) :
    reflectedValue n (reflectSeq n w) = ∑ p ∈ central n, w p * ZwsAudit.theta p :=
  frame_reflect h (fun p => w p * ZwsAudit.theta p)

lemma cross_value (h : frameAt n) (D : ℕ) :
    reflectedValue n (factor D) =
      ∑ p ∈ central n, ZwsAudit.theta p * factor D (n-p) := by
  rw [reflectedValue,←frame_reflect h (fun p => ZwsAudit.theta p * factor D (n-p))]
  refine sum_congr rfl fun p hp => ?_
  have hn := h.large
  rw [Coupled.central_eq (by omega : 1 ≤ n)] at hp
  rw [Nat.sub_sub_self (zone_pair hp).1,mul_comm]

theorem cross_bound (h : frameAt n) (hc : 0 ≤ C)
    (hr : GoodRows n (Coupled.start n) (Coupled.stop n) C) (hd : D ≤ Coupled.start n) :
    |reflectedValue n (factor D) - (central n).card * truncSigma n D| ≤ 16*D*C := by
  have hn := h.large
  rw [cross_value h,Coupled.central_eq (by omega : 1 ≤ n)]
  simpa only [leftDiff,sum_sub_distrib,sum_const,nsmul_eq_mul] using
    trace_left_bound hc hr hd h.sorted le_rfl

def alignedValue (n D : ℕ) :=
  ∑ p ∈ central n, (ZwsAudit.theta p - factor D p)*ZwsAudit.theta p

def distort (n D : ℕ) (t : ℝ) (p : ℕ) :=
  factor D p + t*(ZwsAudit.theta (n-p)-factor D (n-p))

lemma distort_value (h : frameAt n) (D : ℕ) (t : ℝ) :
    reflectedValue n (distort n D t) = reflectedValue n (factor D) + t * alignedValue n D := by
  have hh := flip_value h (fun p => ZwsAudit.theta p - factor D p)
  simp only [reflectedValue,distort,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  rw [alignedValue,←hh]
  rfl

#print axioms frame_reflect
#print axioms flip_table
#print axioms flip_value
#print axioms cross_value
#print axioms cross_bound
#print axioms distort_value

end ZwsAudit.PrimeMark
end
