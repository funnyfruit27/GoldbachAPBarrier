import ZwsCheckPrimeMarkNormFrozen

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

def mixedNorm (n D p : ℕ) := (shortForm n D p).dual (roughForm n D p) 0
def squareNorm (n D p : ℕ) := (roughForm n D p).dual (roughForm n D p) 0

lemma mean_difference (hd : D ≤ 8*standard n) (p : ℕ) :
    meanAt n D p = log p * (shortForm n (8*standard n) p).dual (roughForm n D p) 0
      - log p * mixedNorm n D p := by
  have hh : Icc 1 (8*standard n) \ Icc 1 D = Ioc D (8*standard n) := by
    ext d
    rw [Finset.mem_sdiff,mem_Icc,mem_Icc,mem_Ioc]
    omega
  rw [mixedNorm,← mul_sub,← DivForm.pair_avg,← DivForm.pair_avg]
  simp only [meanAt,boundaryForm,latticeBox,shortForm,maskForm,roughForm,DivForm.avg,
    DivForm.pair,DivForm.single,id_eq,sum_product]
  rw [← sum_sdiff (Icc_subset_Icc_right hd),hh,add_sub_cancel_right,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun u _ => by rw [latticeWeight,latticeMod]; ring

theorem mean_exact (hw : RamWindow n D) (hl : 1 ≤ log p) :
    meanAt n D p = 1 - log p * mixedNorm n D p := by
  have hn : (roughForm n D p).within (standard n) :=
    fun _ h => (rough_within n D p _ h).trans hw.valid
  rw [mean_difference (hw.dsmall.trans (by omega)),full_projection hl hn,rough_unit hw]

#print axioms mean_difference
#print axioms mean_exact

end ZwsAudit.PrimeMark
end
