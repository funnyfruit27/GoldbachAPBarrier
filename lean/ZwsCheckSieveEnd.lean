import ZwsCheckSieveResidual
import ZwsCheckMirrorEnd

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

theorem same_goal : Original ↔ ZwsAudit.Original := Iff.rfl
theorem same_local (n : ℕ) : LocalGRH n ↔ ZwsAudit.LocalGRH n := Iff.rfl

theorem exact_route (h : ∀ᶠ n : ℕ in atTop, Even n → ZwsAudit.LocalGRH n →
    ∃ a b : ℕ, Upper n a b ∧ ∃ P : Finset ℕ, countLine n < surplus n a b P) :
    ZwsAudit.Original := same_goal.mp (original_of_surplus h)

#print axioms same_goal
#print axioms same_local
#print axioms exact_route
#print axioms prime_relative
#print axioms no_deficit
#print axioms fixed_power
#print axioms middle_supply
#print axioms surplus_exact

end ZwsAudit.Sieve
end
