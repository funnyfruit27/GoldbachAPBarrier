import ZwsCheckPrimeMarkEdgeLin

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

variable {v : ℕ → ℝ}

def edgeSignal (n D E : ℕ) (v : ℕ → ℝ) (p : ℕ) :=
  leanRatio (standard n) D p * stencil E v (n-p) * signedValue n p

lemma edge_decompose (hq : 1 ≤ standard n) (hd : 1 ≤ D) (he : 1 ≤ E)
    (hv : unitRule E v) (p : ℕ) :
    edgeSignal n D E v p = signedValue n p +
    boxProbe n D E (dualWeight (edgeA (standard n)) v) p +
    boxProbe n D E (dualWeight (edgeB (standard n)) v) p * invLog p := by
  unfold edgeSignal leanRatio boxProbe
  rw [add_mul,mul_right_comm _ (invLog p),dual_product hd he,dual_product hd he,
    (edge_unit hq).1,(edge_unit hq).2,hv.1]
  ring

def measureX (n a b : ℕ) (w : ℕ → ℝ) :=
  ∑ p ∈ tunedSet n a b, w p

lemma edge_compare (hq : 1 ≤ standard n) (hd : 1 ≤ D) (he : 1 ≤ E)
    (hv : unitRule E v)
    (ha : broadBound n (boxProbe n D E (dualWeight (edgeA (standard n)) v)) C)
    (hb : broadBound n (boxProbe n D E (dualWeight (edgeB (standard n)) v)) C)
    (hw : Piece n a b)
    (hh : |errorAt n a b - ∑ p ∈ tunedSet n a b, signedValue n p| ≤ C) :
    |errorAt n a b - measureX n a b (edgeSignal n D E v)| ≤ 3*C := by
  simp only [measureX,edge_decompose hq hd he hv,sum_add_distrib]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp (ha a b hw),
    abs_le.mp (hb.invLeft a b hw)]

#print axioms edge_decompose
#print axioms edge_compare

end ZwsAudit.PrimeMark
end
