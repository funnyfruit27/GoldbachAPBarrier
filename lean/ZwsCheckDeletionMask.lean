import ZwsCheckSieveResidual

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Deletion
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

def deleted (n : ℕ) := (Icc 1 n).filter fun p => p.Prime ∧ (n-p).Prime
def keep (n p : ℕ) : ℝ := if p ∈ deleted n then 0 else 1
def shadow (n p : ℕ) := keep n p * theta p
def modified (n : ℕ) (V : ℕ → ℝ) (p : ℕ) := keep n p * V p
def centralValue (n : ℕ) (F : ℕ → ℝ) : ℝ :=
  (∑ p ∈ central n, F p * F (n-p)) / n

theorem deleted_iff : p ∈ deleted n ↔ p.Prime ∧ (n-p).Prime := by
  rw [deleted,mem_filter]
  refine ⟨And.right, fun h => ⟨mem_Icc.mpr ⟨h.1.pos,?_⟩, h⟩⟩
  have := h.2.pos
  omega

theorem keep_range (n p : ℕ) : keep n p = 0 ∨ keep n p = 1 := by
  unfold keep
  split <;> simp

theorem shadow_support (n p : ℕ) :
    shadow n p = if p.Prime ∧ ¬(n-p).Prime then Real.log p else 0 := by
  by_cases h : p.Prime <;> by_cases h' : (n-p).Prime <;>
    simp [shadow,keep,deleted_iff,theta,h,h']

theorem shadow_square (n p : ℕ) : (shadow n p)^2 = shadow n p * Real.log p := by
  rw [shadow_support]
  split <;> ring

theorem shadow_zero (n p : ℕ) : shadow n p * shadow n (n-p) = 0 := by
  rw [shadow_support,shadow_support]
  split
  next h => simp [h.2]
  next => exact zero_mul _

theorem shadow_pairless (n : ℕ) : centralValue n (shadow n) = 0 := by
  simp [centralValue, shadow_zero]

theorem preserved (n p : ℕ) (h : p ∉ deleted n) : shadow n p = theta p := by
  simp [shadow, keep,h]

theorem delete_total {E : Type*} [NormedAddCommGroup E] (n : ℕ) (S : Finset ℕ) (F : ℕ → E)
    (ht : 0 ≤ t) (hb : ∀ p ∈ S ∩ deleted n, ‖F p‖ ≤ t) :
    ‖(∑ p ∈ S, F p) - ∑ p ∈ S \ deleted n, F p‖ ≤ ((deleted n).card:ℝ)*t := by
  have hs : (∑ p ∈ S \ deleted n, F p) + ∑ p ∈ S ∩ deleted n, F p = ∑ p ∈ S, F p :=
    by
      have hu : S \ deleted n = S \ (S ∩ deleted n) := by
        ext x; rw [Finset.mem_sdiff,Finset.mem_sdiff,mem_inter]; tauto
      rw [hu]
      exact sum_sdiff inter_subset_left
  rw [← hs,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ t hb).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) ht

theorem modified_sum (n : ℕ) (S : Finset ℕ) (V : ℕ → ℝ) :
    ∑ p ∈ S, modified n V p = ∑ p ∈ S \ deleted n, V p := by
  have he : S \ deleted n = S.filter (· ∉ deleted n) := by ext; simp
  rw [he,sum_filter]
  exact sum_congr rfl fun p _ => by by_cases hp : p ∈ deleted n <;> simp [modified,keep,hp]

#print axioms shadow_support
#print axioms shadow_square
#print axioms shadow_zero
#print axioms shadow_pairless
#print axioms delete_total
#print axioms modified_sum

end ZwsAudit.Deletion
end
