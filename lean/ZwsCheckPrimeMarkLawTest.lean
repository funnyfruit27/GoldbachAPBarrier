import ZwsCheckPrimeMarkLawSharp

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

variable [NeZero M]

/-- A test whose two Boolean coordinates occur without a mixed difference.
    All its coefficients can still depend on the full pair of residues. -/
def SingleTest (f : ZMod M → Bool → Bool → ℝ) : Prop :=
  ∀ x, f x true true - f x true false - f x false true + f x false false = 0

omit [NeZero M] in
lemma MarkLaw.affine (w : MarkLaw n M L T) {f : ZMod M → Bool → Bool → ℝ}
    (hf : SingleTest f) (x : ZMod M) :
    (∑ a : Bool, ∑ b : Bool, w.mass x a b * f x a b) =
      f x false false + markChance L x * (f x true false - f x false false) +
        markChance T ((n:ZMod M)-x) * (f x false true - f x false false) := by
  have hu := w.prob x
  rw [← w.left,← w.right]
  simp only [Fintype.sum_bool] at hu ⊢
  linarith only [congrArg (fun z => z * f x false false) hu,
    congrArg (fun z => w.mass x true true * z) (hf x)]

theorem MarkLaw.same (w v : MarkLaw n M L T) {f : ZMod M → Bool → Bool → ℝ}
    (hf : SingleTest f) : w.avg f = v.avg f := by
  simp only [MarkLaw.avg,w.affine hf,v.affine hf]

lemma MarkLaw.mono (w : MarkLaw n M L T) {f g : ZMod M → Bool → Bool → ℝ}
    (h : ∀ x a b, f x a b ≤ g x a b) : w.avg f ≤ w.avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => sum_le_sum fun a _ => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (h x a b) (w.nn x a b)) (Nat.cast_nonneg _)

theorem no_single_bound (hl : 2 ≤ L*unitFraction M) (ht : 2 ≤ T*unitFraction M)
    (w : MarkLaw n M L T) {f : ZMod M → Bool → Bool → ℝ}
    (hf : SingleTest f) (hb : ∀ x a b, f x a b ≤ primeMark L a * primeMark T b) :
    w.avg f ≤ 0 := by
  obtain ⟨v,hv⟩ := law_avoids n hl ht
  rw [w.same v hf,← v.joint_vanish hv]
  exact v.mono hb

#print axioms MarkLaw.affine
#print axioms MarkLaw.same
#print axioms MarkLaw.mono
#print axioms no_single_bound

end ZwsAudit.PrimeMark
end
