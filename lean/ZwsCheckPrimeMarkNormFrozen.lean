import ZwsCheckPrimeMarkNormProject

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

def shortForm (n D p : ℕ) := DivForm.single D (fun d => localWeight n d p)
def maskForm (n : ℕ) := DivForm.single (gateCut n) (gateRule n)
def roughForm (n D p : ℕ) := (shortForm n D p).pair (maskForm n)

lemma rough_within (n D p : ℕ) : (roughForm n D p).within (D*gateCut n) :=
  DivForm.pair_within (DivForm.single_within _ _) (DivForm.single_within _ _)

lemma rough_unit (hw : RamWindow n D) (p : ℕ) : (roughForm n D p).evalAt 1 = 1 := by
  have hq := hw.dpos.trans hw.dsmall
  have ht : gateRule n 1 = 1 := (binomial_ok _ _ (gateCut n)).1
  rw [roughForm,DivForm.pair_eval,shortForm,maskForm,DivForm.single_unit hw.dpos,
    DivForm.single_unit hw.gpos,ht,localWeight,(edge_unit hq).1,(edge_unit hq).2]
  ring

lemma local_slope (hl : 1 ≤ log p) (n d : ℕ) :
    log p * localWeight n d p =
      atomCoef (standard n) d + (log p-levelSum (standard n))/gap (standard n) *
        (atomCoef (8*standard n) d - atomCoef (standard n) d) := by
  have hp : log p ≠ 0 := by linarith
  rw [localWeight,invLog,max_eq_right hl,mul_add,mul_left_comm (log p),mul_inv_cancel₀ hp,
    edgeB,edgeA]
  ring

lemma local_projection (hl : 1 ≤ log p) (he : 1 ≤ e) (hu : e ≤ standard n) :
    (∑ d ∈ Icc 1 (8*standard n), log p * localWeight n d p * Coupled.rate 0 e d) =
      divides e 1 := by
  have hq : standard n ≤ 8*standard n := by omega
  simp only [local_slope hl,add_mul,mul_assoc,sub_mul,sum_add_distrib,← mul_sum,sum_sub_distrib,
    atom_projection he hu hq,atom_projection he (hu.trans hq) le_rfl]
  ring

lemma full_projection {ι : Type} {R : DivForm ι} (hl : 1 ≤ log p)
    (hr : R.within (standard n)) :
    log p * (shortForm n (8*standard n) p).dual R 0 = R.evalAt 1 := by
  simp only [shortForm,DivForm.single,DivForm.dual,DivForm.evalAt,id_eq]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum,← local_projection hl (R.pos j hj) (hr j hj),mul_sum]
  exact sum_congr rfl fun d _ => by ring

#print axioms rough_within
#print axioms rough_unit
#print axioms local_slope
#print axioms local_projection
#print axioms full_projection

end ZwsAudit.PrimeMark
end
