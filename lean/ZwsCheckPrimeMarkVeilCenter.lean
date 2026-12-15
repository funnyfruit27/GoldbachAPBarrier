import ZwsCheckPrimeMarkVeilTable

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

variable {ι : Type} [Fintype ι]

lemma fourCell_mean (a b c d B D : ℝ) {f g : ι → ℝ}
    (hf : ∑ x, f x = B*(Fintype.card ι:ℝ))
    (hg : ∑ x, g x = B*(Fintype.card ι:ℝ))
    (hj : ∑ x, f x*g x = (B*D)*(Fintype.card ι:ℝ)) :
    (∑ x, fourCell a b c d (f x) (g x)) =
      (a*(B*D)+b*(B-B*D)+c*(B-B*D)+d*(1-2*B+B*D))*(Fintype.card ι:ℝ) := by
  simp only [fourCell,sum_add_distrib,← mul_sum,hf,hg,hj,sum_const,nsmul_eq_mul,card_univ]
  ring

lemma vTable_mean (h : StableOdds C Z) (both : Bool) {f g : ι → ℝ}
    (hf : ∑ x, f x = C*(Fintype.card ι:ℝ))
    (hg : ∑ x, g x = C*(Fintype.card ι:ℝ))
    (hj : ∑ x, f x*g x = (C*Z)*(Fintype.card ι:ℝ)) :
    (∑ x, vTable both C Z (f x) (g x)) = 0 := by
  have h1 := h.slots.1
  have h2 := h.slots.2.1
  cases both <;> simp only [vTable,ite_true,Bool.false_eq_true,ite_false] <;>
    rw [fourCell_mean _ _ _ _ C Z hf hg hj] <;>
    apply mul_eq_zero_of_left <;>
    simp only [neg_mul,div_mul_cancel₀ _ h2.ne'] <;> field_simp <;> ring

lemma unitFlag_avg (M : ℕ) [NeZero M] :
    (∑ x : ZMod M, unitFlag x) = unitFraction M * (Fintype.card (ZMod M):ℝ) := by
  have h0 := NeZero.pos M
  have ht := sum_unit_only (M:=M) (fun _ => (1:ℝ))
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one,ZMod.card_units_eq_totient] at ht
  rw [unitFraction,ZMod.card,div_mul_cancel₀ _ (by positivity)]
  exact ht

lemma vTable_zeros [NeZero M] (h : StableOdds (unitFraction M) (reducibleDensity n M)) (both : Bool) :
    (∑ x : ZMod M, vTable both (unitFraction M) (reducibleDensity n M)
      (unitFlag x) (unitFlag ((n:ZMod M)-x))) = 0 := by
  have h0 := NeZero.pos M
  refine vTable_mean h both (unitFlag_avg M)
    (((Equiv.subLeft (n:ZMod M)).sum_comp unitFlag).trans (unitFlag_avg M)) ?_
  rw [ZMod.card]
  exact (div_eq_iff (by positivity : (M:ℝ) ≠ 0)).mp (joint_flags n M)

#print axioms fourCell_mean
#print axioms vTable_mean
#print axioms unitFlag_avg
#print axioms vTable_zeros

end ZwsAudit.PrimeMark
end
