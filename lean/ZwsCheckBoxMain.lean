import ZwsCheckBoxDecile
import ZwsCheckBoxCentral

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

/-- A common signed mass certificate at the two fixed splines is destroyed if
    either surviving sum is sufficiently small after a legal erasure. -/
theorem erase_one (g : Global) (h : ∀ d : ℝ, 0 < d → ∃ t : ℝ, 0 < t ∧ t ≤ d ∧
    ∀ᶠ n : ℕ in atTop, Even n → Sieve.LocalGRH n →
    ∃ (F₀ : Finset Tile) (S : Finset ℕ), Valid n 6400 F₀ ∧ S ⊆ cloud n t ∧
      volume F₀ ≤ expected (n/2) (5*n/8)/10 ∧
      ((covered n (2/100) F₀ S ∧ retained n t (2/100) S ≤ (2/9)*bench n) ∨
       (covered n (201/20000) F₀ S ∧ retained n t (201/20000) S ≤ (1/3)*bench n))) :
    Sieve.Original := by
  apply route g
  intro d hd
  obtain ⟨t,ht,hx,hh⟩ := h d hd
  refine ⟨t,ht,hx,?_⟩
  filter_upwards [hh] with n h ev hg
  obtain ⟨F₀,S,hf,hs,hv,hc⟩ := h ev hg
  intro he
  rcases hc with ⟨hl,hu⟩|⟨hl,hu⟩
  · exact (he.1 _ _ hf hs hl hv).not_ge hu
  exact (he.2 _ _ hf hs hl hv).not_ge hu

#print axioms erase_one
#print axioms central
#print axioms uniform
#print axioms aggregate
#print axioms both_deciles

end ZwsAudit.Box
end
