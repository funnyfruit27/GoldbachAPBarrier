import ZwsCheckMomentTail

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open Finset Real PrimeSimplex ZwsAudit.Balance ZwsAudit.Sieve ZwsAudit.Hinge
open ZwsAudit.Slice
variable {K : ℝ × ℝ → ℝ} {u : Fin k → ℝ} {y : Fin (k+1) → ℕ} {η : ℝ} {d x : ℕ}

/-- A single pointwise obstruction, without a roughness parameter. -/
def FullLower (c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
    c * Zero.bench n < signedRow n

theorem full_lower (g₀ : Global) (hc : c < 1-twiceV) : FullLower c := by
  let e := (1-twiceV-c)/2
  have he : 0 < e := half_pos (sub_pos.mpr hc)
  obtain ⟨d,hd,_,h1⟩ := necessary g₀ he
  obtain ⟨b,hb,_,h2⟩ := left_tail e he
  have ht := lt_min hd hb
  filter_upwards [h1 _ ht (min_le_left _ _),h2 _ ht (min_le_right _ _)]
    with n h3 h4 ev hm
  have h5 := h3 ev hm
  have h6 := (abs_lt.mp (h4 ev hm)).1
  unfold parity at h5
  unfold signedRow
  dsimp only [e] at h5 h6
  linarith only [h5,h6]

/-- The remaining upper bound includes prime complements and all small factors. -/
def Avoid (c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n → Sieve.LocalGRH n → signedRow n ≤ c * Zero.bench n

theorem finish (h1 : FullLower c) (h2 : Avoid c) : Sieve.Original := by
  apply goal_of_escape
  filter_upwards [h1,h2] with n hn hm ev hg
  exact lt_of_not_ge (fun h => (hn ev h).not_ge (hm ev hg))

def outstanding : Prop := ∃ c : ℝ, c < 1-twiceV ∧ Avoid c

theorem route (g₀ : Global) (h : outstanding) : Sieve.Original := by
  obtain ⟨c,hc,h⟩ := h
  exact finish (full_lower g₀ hc) h

#print axioms full_lower
#print axioms finish
#print axioms route

end ZwsAudit.Moment
end
