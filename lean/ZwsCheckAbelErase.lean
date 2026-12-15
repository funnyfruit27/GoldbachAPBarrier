import ZwsCheckAbelJoint

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Abel
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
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
open ZwsAudit.Pivot hiding Remaining
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma variation_square (hs : U ⊆ Crown.common n i j) :
    (∑ p ∈ U, |modelValue n p|)^2 ≤
    (∑ p ∈ Crown.common n i j, plain (standard n) p ^ 2) * (U.card * log n ^ 2) := by
  have hh := sum_mul_sq_le_sq_mul_sq U (fun x => |plain (standard n) x|)
    (fun p => |log (n-p:ℕ)|)
  simp only [sq_abs] at hh
  simp only [modelValue,abs_mul]
  refine hh.trans ?_
  exact mul_le_mul (sum_le_sum_of_subset_of_nonneg hs (by intros;positivity))
    (Crown.secondary_square _ _) (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem thin :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ i : ℕ, ∀ᶠ n : ℕ in atTop, Even n →
      ∀ j : ℕ, ∀ U : Finset ℕ, U ⊆ Crown.common n i j →
        U.card * log n ^ 2 * Crown.stretch i ^ 2 ≤ δ * capacityAt n →
        ∑ p ∈ U, |modelValue n p| ≤ ε * capacityAt n := by
  obtain ⟨K,hK,h⟩ := on_common
  intro ε he
  refine ⟨ε^2/K,by positivity,fun i => ?_⟩
  filter_upwards [h i,eventually_ge_atTop 2] with n ht hn ev j U hs hu
  have hx := capacity_nonneg hn ev
  have h1 := (variation_square hs).trans
    (mul_le_mul_of_nonneg_right (ht ev j) (by positivity))
  refine le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) (h1.trans ?_)
  calc
    _ = K * capacityAt n * (U.card * log n ^ 2 * Crown.stretch i ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ K*capacityAt n)
    _ = _ := by field_simp

#print axioms variation_square
#print axioms thin

end ZwsAudit.Abel
end
