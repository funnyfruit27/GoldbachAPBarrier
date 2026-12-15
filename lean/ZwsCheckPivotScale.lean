import ZwsCheckPivotFloor

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Pivot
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma floor_error (f : ℕ → ℝ) (hf : ∀ d, |f d| ≤ 1) (x : ℕ) :
    |x * harmonicSum f x - ∑ y ∈ Icc 1 x, sumOver f y| ≤ (x:ℝ) := by
  rw [floor_count,harmonicSum,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have he : ∑ _ ∈ Icc 1 x, (1:ℝ) = (x:ℝ) := by simp
  refine le_trans ?_ he.le
  refine sum_le_sum fun d hd => ?_
  rw [show (x:ℝ)*(f d/d)-f d*((x/d:ℕ):ℝ) =
    f d*((x:ℝ)/d-((x/d:ℕ):ℝ)) by ring,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf d)).trans (floor_cost (mem_Icc.mp hd).1 _)

theorem bounded_sum (f : ℕ → ℝ) (hf : ∀ d, |f d| ≤ 1)
    (hs : ∀ y, |sumOver f y| ≤ 1) (x : ℕ) :
    |harmonicSum f x| ≤ 2 := by
  by_cases hx : x = 0
  · simp [hx,harmonicSum]
  have h1 : |∑ y ∈ Icc 1 x, sumOver f y| ≤ (x:ℝ) := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun y _ => hs y).trans_eq ?_)
    simp
  have h2 := abs_sub_le ((x:ℝ)*harmonicSum f x) (∑ y ∈ Icc 1 x, sumOver f y) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg x)] at h2
  refine le_of_mul_le_mul_left ?_ (show 0 < (x:ℝ) by positivity)
  linarith only [h2,floor_error f hf x,h1]

#print axioms bounded_sum

end ZwsAudit.Pivot
end
