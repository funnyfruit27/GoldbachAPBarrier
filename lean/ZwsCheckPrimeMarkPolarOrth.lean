import ZwsCheckPrimeMarkPolarEntry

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

variable {ι κ : Type} {P : DivForm ι} {R : DivForm κ}

def DivForm.orthAt (P : DivForm ι) (X q : ℕ) :=
  P.modeAt q - (selbergBlock X).modeAt q / levelSum X

lemma ortho_expand (hp : P.within X) (_hr : R.within X) :
    (∑ q ∈ Icc 1 X, Tune.ram 0 q * P.orthAt X q * R.orthAt X q) =
      P.dual R 0 - (selbergBlock X).dual P 0 / levelSum X -
        (selbergBlock X).dual R 0 / levelSum X +
          (selbergBlock X).dual (selbergBlock X) 0 / (levelSum X)^2 := by
  have hx : (selbergBlock X).within X := DivForm.single_within X _
  rw [DivForm.diagonal hp,DivForm.diagonal hx,DivForm.diagonal hx,DivForm.diagonal hx]
  simp only [DivForm.biprod,sum_div,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun q _ => by rw [DivForm.orthAt,DivForm.orthAt];ring

lemma ortho_identity (hx : 1 ≤ X) (hp : P.within X) (hr : R.within X)
    (ha : P.evalAt 1 = 1) (hb : R.evalAt 1 = 1) (p : ℕ) :
    log p * P.dual R 0 - 1 = (log p / levelSum X - 1) +
      ∑ q ∈ Icc 1 X, (log p * Tune.ram 0 q) * P.orthAt X q * R.orthAt X q := by
  have hf : (∑ q ∈ Icc 1 X, (log p * Tune.ram 0 q) * P.orthAt X q * R.orthAt X q) =
      log p * ∑ q ∈ Icc 1 X, Tune.ram 0 q * P.orthAt X q * R.orthAt X q := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hf,ortho_expand hp hr,selberg_projection hp,selberg_projection hr,selberg_size hx,ha,hb]
  have h1 := level_pos hx
  field_simp
  ring

theorem polar_orthogonal (hw : RamWindow n D) (hu : RamWindow n E)
    (hd : D ≤ X) (he : E ≤ X) (p : ℕ) :
    polarKernel n p D E = (log p / levelSum (X*gateCut n) - 1) +
      ∑ q ∈ Icc 1 (X*gateCut n), (log p * Tune.ram 0 q) *
        (roughForm n D p).orthAt (X*gateCut n) q * (roughForm n E p).orthAt (X*gateCut n) q := by
  have h1 : (roughForm n D p).within (X*gateCut n) :=
    fun i hi => (rough_within n D p i hi).trans (Nat.mul_le_mul_right _ hd)
  have h2 : (roughForm n E p).within (X*gateCut n) :=
    fun i hi => (rough_within n E p i hi).trans (Nat.mul_le_mul_right _ he)
  exact ortho_identity (Nat.mul_pos (hw.dpos.trans hd) hw.gpos) h1 h2 (rough_unit hw p)
    (rough_unit hu p) p

#print axioms ortho_expand
#print axioms ortho_identity
#print axioms polar_orthogonal

end ZwsAudit.PrimeMark
end
