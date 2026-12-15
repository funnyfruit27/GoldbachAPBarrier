import ZwsCheckPrimeMarkEdgeSignal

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

def turns (Q D p : ℕ) : Prop := Tune.profile Q p * leanProfile Q D p < 0
def edgeRemainder (Q D p : ℕ) := Tune.profile Q p - leanProfile Q D p
def logRatio (n p : ℕ) := log (n-p:ℕ) / log p

lemma turns_edge (hd : D ≤ 8*Q) (ht : turns Q D p) : onEdge Q D p := by
  by_contra hu
  rw [turns,away_profile hd hu] at ht
  exact (mul_self_nonneg _).not_gt ht

lemma edge_density (hp : 1 ≤ log p) (n D E : ℕ) (v : ℕ → ℝ) :
    edgeSignal n D E v p = stencil E v (n-p) * logRatio n p *
      (Tune.profile (standard n) p * leanProfile (standard n) D p) := by
  rw [edgeSignal,lean_ratio hp,signedValue,baseValue,logRatio]
  ring

lemma edge_negative (hp : 1 ≤ log p) (hm : 1 ≤ log (n-p:ℕ)) :
    edgeSignal n D E v p < 0 ↔
      (0 < stencil E v (n-p) ∧ turns (standard n) D p) ∨
      (stencil E v (n-p) < 0 ∧
        0 < Tune.profile (standard n) p * leanProfile (standard n) D p) := by
  have hl : 0 < logRatio n p := div_pos (by linarith) (by linarith)
  rw [edge_density hp,mul_neg_iff,mul_pos_iff_of_pos_right hl]
  simp only [mul_neg_iff,hl.not_gt,hl,and_false,and_true,false_or,turns]

lemma edge_negative_pos (hp : 1 ≤ log p) (hm : 1 ≤ log (n-p:ℕ))
    (hw : 0 ≤ stencil E v (n-p)) :
    edgeSignal n D E v p < 0 ↔ 0 < stencil E v (n-p) ∧ turns (standard n) D p :=
  (edge_negative hp hm).trans (or_iff_left fun hx => hw.not_gt hx.1)

lemma edge_square (hp : 1 ≤ log p) (n D E : ℕ) (v : ℕ → ℝ) :
    4 * edgeSignal n D E v p = stencil E v (n-p) * logRatio n p *
      ((Tune.profile (standard n) p + leanProfile (standard n) D p)^2 -
       edgeRemainder (standard n) D p ^ 2) := by
  rw [edge_density hp,edgeRemainder]
  ring

lemma turns_size (ht : turns Q D p) :
    |edgeRemainder Q D p| = |Tune.profile Q p| + |leanProfile Q D p| := by
  rcases mul_neg_iff.mp ht with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [edgeRemainder,abs_of_pos (by linarith : 0 < Tune.profile Q p - leanProfile Q D p),
      abs_of_pos h1,abs_of_neg h2,sub_eq_add_neg]
  rw [edgeRemainder,abs_of_neg (by linarith : Tune.profile Q p - leanProfile Q D p < 0),
    abs_of_neg h1,abs_of_pos h2]
  ring

#print axioms turns_edge
#print axioms edge_density
#print axioms edge_negative
#print axioms edge_negative_pos
#print axioms edge_square
#print axioms turns_size

end ZwsAudit.PrimeMark
end
