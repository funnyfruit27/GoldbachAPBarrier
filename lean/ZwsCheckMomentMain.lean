import ZwsCheckMomentPanelSum

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open ZwsAudit.Hinge AquilaSpline.Fit AquilaSpline.SourceSpline
variable {b : Panel} {ps : List Panel} {r s : ℤ}

open ZwsAudit.Sieve

def twiceV := 2 * (∑' k, AquilaSpline.variation 1 profile k)

def parity (n : ℕ) (δ : ℝ) := moebiusF n δ (left panels)

theorem true_cap (g₀ : Balance.Global) (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      totalF n δ (left panels) - parity n δ ≤ (twiceV+ε)*Zero.bench n := by
  have hp := priced g₀ profile_pair (left_cont panels) panels_identity hd hd' he
  have h0 := flat_origin profile_pair
  unfold cost at hp
  simp only [h0,add_zero] at hp
  exact hp

theorem necessary (g₀ : Balance.Global) (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
      ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
        (1-twiceV-ε) * Zero.bench n < parity n δ := by
  obtain ⟨d,hd,h1,h2⟩ := left_main g₀ (ε/2) (by positivity)
  refine ⟨d,hd,h1,fun δ ht hu => ?_⟩
  filter_upwards [true_cap g₀ ht (hu.trans h1) (half_pos he),h2 δ ht hu]
    with n hb hc ev hm
  linarith only [hb ev,(abs_lt.mp (hc ev hm)).1]

def Required (c : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      c * Zero.bench n < parity n δ

theorem for_any (g₀ : Balance.Global) (hc : c < 1-twiceV) : Required c := by
  have h := necessary g₀ (sub_pos.mpr hc)
  rwa [sub_sub_cancel] at h

#print axioms true_cap
#print axioms necessary
#print axioms for_any

end ZwsAudit.Moment
end
