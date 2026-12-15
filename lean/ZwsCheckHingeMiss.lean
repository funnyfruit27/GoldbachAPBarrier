import ZwsCheckHingeRough
import ZwsCheckHingeBudget

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem forced_mass (g : Global) (hxy : band x y) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
        |hull n (n/2) (5*n/8) t x y - bench n| < ε * bench n := by
  obtain ⟨C,hC,h⟩ := rough_profile g hxy
  obtain ⟨δ,h1,h2,h3⟩ := shrink hC he
  refine ⟨δ,h1,h2,fun t ht hu => ?_⟩
  filter_upwards [h t ht (hu.trans h2) 1,h3 t ht hu,whole_window] with n h₁ h₂ hw ev hm
  exact (h₁ ev (hw ev)).trans_lt (h₂ ev hm)

theorem same_window (g : Global) (hxy : band x y) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
        (1-ε)*bench n < hull n (n/2) (5*n/8) t x y ∧
        hull n (n/2) (5*n/8) t x y < (1+ε)*bench n := by
  obtain ⟨δ,h1,h2,hh⟩ := forced_mass g hxy he
  refine ⟨δ,h1,h2,fun t ht hu => ?_⟩
  filter_upwards [hh t ht hu] with n hn ev hm
  obtain ⟨hu',hv⟩ := abs_lt.mp (hn ev hm)
  constructor <;> linarith

#print axioms forced_mass
#print axioms same_window

end ZwsAudit.Hinge
end
