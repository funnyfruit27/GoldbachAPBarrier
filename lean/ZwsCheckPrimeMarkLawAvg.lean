import ZwsCheckPrimeMarkLawCell
import ZwsCheckPrimeMarkLawLift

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

def primeMark (L : ℝ) (a : Bool) := if a then L else 0
lemma primeMark_square (L : ℝ) (a : Bool) :
    primeMark L a ^ 2 = primeMark L a * L := by
  cases a <;> simp [primeMark,sq]

variable [NeZero M] [NeZero d]

def MarkLaw.avg (w : MarkLaw n M L T) (f : ZMod M → Bool → Bool → ℝ) :=
  (∑ x, ∑ a : Bool, ∑ b : Bool, w.mass x a b * f x a b)/(M:ℝ)

lemma MarkLaw.nonneg (w : MarkLaw n M L T) {f : ZMod M → Bool → Bool → ℝ}
    (hf : ∀ x a b, 0 ≤ f x a b) : 0 ≤ w.avg f :=
  div_nonneg (sum_nonneg fun x _ => sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (w.nn x a b) (hf x a b)) (Nat.cast_nonneg _)

lemma MarkLaw.uniform (w : MarkLaw n M L T) (f : ZMod M → ℝ) :
    w.avg (fun x _ _ => f x) = (∑ x, f x)/(M:ℝ) := by
  simp only [MarkLaw.avg,← sum_mul,w.prob,one_mul]

lemma MarkLaw.total (w : MarkLaw n M L T) : w.avg (fun _ _ _ => 1) = 1 := by
  simpa [ZMod.card,NeZero.ne M] using w.uniform (fun _ => 1)

lemma chance_avg (h : 0 < L) (f : ZMod M → ℝ) :
    (∑ x, markChance L x * (L*f x))/(M:ℝ) = (∑ u : (ZMod M)ˣ, f u)/(M.totient:ℝ) := by
  have hm := NeZero.pos M
  have hv := Nat.totient_pos.mpr hm
  have h1 (x : ZMod M) : markChance L x * (L*f x) =
      (M:ℝ)/(M.totient:ℝ)*(if IsUnit x then f x else 0) := by
    rw [markChance,unitFraction]
    split
    · field_simp
    ring
  simp only [h1,← mul_sum,sum_unit_only]
  field_simp

lemma MarkLaw.left_weight (w : MarkLaw n M L T) (hl : 0 < L) (f : ZMod M → ℝ) :
    w.avg (fun x a _ => primeMark L a * f x) = (∑ u : (ZMod M)ˣ, f u)/(M.totient:ℝ) := by
  rw [MarkLaw.avg,← chance_avg hl]
  refine congrArg (· / (M:ℝ)) (sum_congr rfl fun x _ => ?_)
  rw [← w.left]
  simp only [← sum_mul,Fintype.sum_bool,primeMark,ite_true,Bool.false_eq_true,ite_false,
    zero_mul,mul_zero,add_zero]

lemma MarkLaw.right_weight (w : MarkLaw n M L T) (ht : 0 < T) (f : ZMod M → ℝ) :
    w.avg (fun x _ b => primeMark T b * f ((n:ZMod M)-x)) =
      (∑ u : (ZMod M)ˣ, f u)/(M.totient:ℝ) := by
  rw [MarkLaw.avg,← chance_avg ht,← (Equiv.subLeft (n:ZMod M)).sum_comp
    (fun x => markChance T x * (T*f x))]
  refine congrArg (· / (M:ℝ)) (sum_congr rfl fun x _ => ?_)
  rw [sum_comm]
  change _ = markChance T ((n:ZMod M)-x) * (T * f ((n:ZMod M)-x))
  rw [← w.right]
  simp only [← sum_mul,Fintype.sum_bool,primeMark,ite_true,Bool.false_eq_true,ite_false,
    zero_mul,mul_zero,add_zero]

#print axioms primeMark_square
#print axioms MarkLaw.nonneg
#print axioms MarkLaw.uniform
#print axioms MarkLaw.total
#print axioms chance_avg
#print axioms MarkLaw.left_weight
#print axioms MarkLaw.right_weight

end ZwsAudit.PrimeMark
end
