import ZwsCheckPivotWeight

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

theorem common_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, ∀ᶠ n : ℕ in atTop, Even n → ∀ j : ℕ,
      ∑ p ∈ Crown.common n i j, plain (standard n) p ^ 2 ≤ C * capacityAt n * Crown.stretch i ^ 3 := by
  obtain ⟨C,hC,h⟩ := moment
  refine ⟨C,hC,?_⟩
  intro i
  filter_upwards [eventually_ge_atTop 2,Crown.border_eventually i 4] with n hn hy ev j
  have hq : standard n ^ 4 ≤ n := by rw [std_cut];exact (brackets n 2).1
  refine (h hn ev hy (Crown.border_mature hy) hq _ (fun _ h1 => Crown.avoids h1)).trans ?_
  have hc := capacity_nonneg hn ev
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (log_nn _) (log_nn _))
    (Crown.border_ratio (by omega) hy) 3) (by positivity)

#print axioms common_moment

end ZwsAudit.Pivot
end
