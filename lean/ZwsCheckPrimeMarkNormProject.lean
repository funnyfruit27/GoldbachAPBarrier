import ZwsCheckPrimeMarkNormPair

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

variable {ι : Type} {R : DivForm ι}

lemma local_zero (e : ℕ) : localMass 0 e = divides e 1 := by
  by_cases h : e = 1
  · simp [h,localMass,divides]
  simp [localMass,divides,Nat.Coprime,h]

lemma atom_projection (he : 1 ≤ e) (hx : e ≤ X) (hu : X ≤ D) :
    (∑ d ∈ Icc 1 D, atomCoef X d * Coupled.rate 0 e d) = divides e 1 := by
  rw [← local_zero,← Rougher.projection 0 he hx]
  simp only [atomCoef,sum_mul]
  rw [sum_comm,Tune.block]
  refine sum_congr rfl fun q hq => ?_
  have hh := (Zero.div_range hq).trans (Icc_subset_Icc_right hu)
  rw [← sum_subset hh (f:=fun d => (if d ∈ q.divisors then Tune.weight q d else 0) *
    Coupled.rate 0 e d) (fun d _ hd => by simp [hd])]
  exact sum_congr rfl fun d hd => by rw [ite_eq_left hd]

def selbergBlock (X : ℕ) := DivForm.single X (atomCoef X)

lemma selberg_projection (hr : R.within X) :
    (selbergBlock X).dual R 0 = R.evalAt 1 := by
  simp only [selbergBlock,DivForm.single,DivForm.dual,DivForm.evalAt,id_eq]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← atom_projection (R.pos j hj) (hr j hj) le_rfl,mul_sum]
  exact sum_congr rfl fun d _ => by ring

lemma selberg_size (hx : 1 ≤ X) :
    (selbergBlock X).dual (selbergBlock X) 0 = levelSum X := by
  have h : (selbergBlock X).within X := DivForm.single_within X _
  rw [selberg_projection h,selbergBlock,
    DivForm.single_unit hx,atom_unit]

lemma level_pos (hx : 1 ≤ X) : 0 < levelSum X := by
  refine lt_of_lt_of_le (show (0:ℝ) < Zero.coeff 1 by simp [Zero.coeff,Zero.mob1]) ?_
  exact single_le_sum (f:=Zero.coeff) (fun _ _ => Zero.coeff_nonneg _)
    (mem_Icc.mpr ⟨le_rfl,hx⟩)

#print axioms local_zero
#print axioms atom_projection
#print axioms selberg_projection
#print axioms selberg_size
#print axioms level_pos

end ZwsAudit.PrimeMark
end
