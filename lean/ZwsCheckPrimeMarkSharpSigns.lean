import ZwsCheckPrimeMarkSharpDual

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open scoped Topology ComplexConjugate
open PrimeMid hiding W
open PrimeWindow SparseMid
open MeasureTheory
variable {X Y R n m p q a b u v j d k i r l A B V M : ℕ} {K T S F L D C ε η δ : ℝ}
  {U : Finset ℕ}



open GoldbachProgression
def recordSign (U : Finset ℕ) (r : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i ∈ U then if 0 ≤ r i then 1 else -1 else 0

lemma record_square (hu : U ⊆ range (6*X+1)) (r : ℕ → ℝ) :
    (∑ i ∈ range (6*X+1), recordSign U r i ^ 2) = (U.card:ℝ) := by
  rw [←sum_subset hu (fun i _ hi => by simp [recordSign,hi])]
  calc
    _ = ∑ _i ∈ U, (1:ℝ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [recordSign,ite_eq_left hi]
      split <;> norm_num
    _ = _ := by simp

lemma record_norm (hu : U ⊆ range (6*X+1)) (r : ℕ → ℝ) (t : ℝ) :
    ‖poly (6*X) (recordSign U r) t‖ ≤ (U.card:ℝ) := by
  apply (norm_sum_le _ _).trans
  rw [←record_square hu r]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,show ∀ x, ‖PrimeMid.e x‖=1 from class_split_aux_norm_abelE,mul_one]
  unfold recordSign
  split_ifs <;> norm_num

lemma record_sum (hu : U ⊆ range (6*X+1)) {r : ℕ → ℝ}
    (hr : ∀ i ∈ U, L/256 ≤ |r i|) :
    (U.card:ℝ)*L/128 ≤ 2*∑ i ∈ range (6*X+1), r i * recordSign U r i := by
  rw [←sum_subset hu (fun i _ hi => by simp [recordSign,hi])]
  calc
    _ = 2*∑ _i ∈ U, L/256 := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun i hi => (hr i hi).trans_eq ?_
      rw [recordSign,ite_eq_left hi]
      split
      next h => rw [abs_of_nonneg h,mul_one]
      next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]

#print axioms record_square
#print axioms record_norm
#print axioms record_sum

end ZwsAudit.PrimeMark
end
