import ZwsCheckSliceForced

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace ZwsAudit.Slice
open PrimeSimplex
variable {k m x q n d j a b : ℕ} {δ α β ε c C t : ℝ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}

open ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Sieve
variable {v z : Fin (k+1) → ℕ} {w : ℕ → ℝ} {r l : ℕ} {D ρ η : ℝ}
variable {G : (i : ℕ) → (Fin i → ℝ) → ℝ}

/-- The open condition is displayed as a separate proposition. The cap
    alone puts no upper bound on this signed arithmetic weight. -/
def outstanding : Prop :=
  ∀ d : ℝ, 0 < d → ∃ δ : ℝ, 0 < δ ∧ δ ≤ d ∧
    ∃ G : (i : ℕ) → (Fin i → ℝ) → ℝ,
      ∀ᶠ n : ℕ in atTop, Even n → Sieve.LocalGRH n → passes n δ G

theorem route (g₀ : Global) (h : outstanding) : Sieve.Original := by
  obtain ⟨d,hd,_,hh⟩ := forced g₀
  obtain ⟨δ,hδ,hu,G,hc⟩ := h d hd
  apply goal_of_escape
  filter_upwards [hh δ hδ hu G,hc] with n hn hm ev hg
  exact lt_of_not_ge fun hsmall => hn ev hsmall (hm ev hg)

#print axioms route
#print axioms central_cap
#print axioms slice_limit

end ZwsAudit.Slice
end
