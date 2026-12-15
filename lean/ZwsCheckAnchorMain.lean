import ZwsCheckAnchorSpread

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Anchor
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Gate ZwsAudit.Zero ZwsAudit.Balance
open ZwsAudit.Cap
open scoped Topology
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem high_spec (hr : r ∈ high n) :
    r.Prime ∧ n.Coprime r ∧ (n:ℝ)^(17/100:ℝ) < r ∧ (r:ℝ) ≤ (n:ℝ)^(1/2:ℝ) ∧
    1/10 * bench n < (r:ℝ) * bias n r := by
  obtain ⟨ht,h⟩ := mem_filter.mp hr
  obtain ⟨hr,he⟩ := mem_filter.mp ht
  obtain ⟨hp,_,h2,hc⟩ := in_factors.mp hr
  exact ⟨hp,hc,he,h2,h⟩

theorem cardinal_bound (n : ℕ) :
    (n:ℝ)^(17/100:ℝ)*harmonic (high n) ≤ ((high n).card:ℝ) := by
  rw [harmonic,mul_sum]
  have he : ∑ _r ∈ high n, (1:ℝ) = ((high n).card:ℝ) := by simp
  refine le_trans ?_ he.le
  refine sum_le_sum fun r hr => ?_
  have h := high_spec hr
  have h1 : (0:ℝ)<r := by exact_mod_cast h.1.pos
  rw [← div_eq_mul_inv,div_le_iff₀ h1,one_mul]
  exact h.2.2.1.le

theorem localization (hg : Global) :
    ∀ᶠ n : ℕ in atTop, Even n → 329/1000 * bench n < drift n →
      123/1250 * bench n^2 < energy n ∧
      9/1610 < harmonic (high n) ∧
      9/1610 * (n:ℝ)^(17/100:ℝ) < ((high n).card:ℝ) := by
  filter_upwards [overall hg,harmonic_bound,eventually_ge_atTop 72] with n h1 h2 hn ev hd
  have hb := Hinge.bench_pos hn ev
  have hh : 9/1610 < harmonic (high n) := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [h1 ev,hd]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  refine ⟨energy_lower hn ev h2.1 hd,hh,?_⟩
  rw [mul_comm]
  exact (mul_lt_mul_of_pos_left hh (by positivity)).trans_le (cardinal_bound n)

theorem forced (hg : Global) (hs : Supply) :
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      123/1250 * bench n^2 < energy n ∧
      9/1610 < harmonic (high n) ∧
      9/1610 * (n:ℝ)^(17/100:ℝ) < ((high n).card:ℝ) := by
  filter_upwards [localization hg,excess_forced hg hs] with n h1 h2 ev hc
  exact h1 ev (h2 ev hc).1

/-- Any one of three upper bounds suffices. All three are still open. -/
def Test (n : ℕ) : Prop :=
  energy n ≤ 123/1250 * bench n^2 ∨
  harmonic (high n) ≤ 9/1610 ∨
  ((high n).card:ℝ) ≤ 9/1610 * (n:ℝ)^(17/100:ℝ)

theorem central (hg : Global) (hs : Supply) :
    ∀ᶠ n : ℕ in atTop, Even n → Test n →
      1/1000 * bench n < ((Gate.genuine n).card:ℝ)*log n^2 ∧ threshold n < centralMass n := by
  filter_upwards [localization hg,price_paid hg hs] with n h1 h2 ev hu
  apply h2 ev
  by_contra! hd
  obtain ⟨he,hh,hc⟩ := h1 ev hd
  rcases hu with h|h|h
  · exact he.not_ge h
  · exact hh.not_ge h
  · exact hc.not_ge h

def Remaining : Prop := ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → Test n

theorem to_original (hg : Global) (hs : Supply) (h : Anchor.Remaining) : Sieve.Original := by
  apply Sieve.goal_of_escape
  filter_upwards [Anchor.central hg hs,h] with n hp hd ev hl
  exact (hp ev (hd ev hl)).2

#print axioms high_spec
#print axioms cardinal_bound
#print axioms localization
#print axioms forced
#print axioms Anchor.central
#print axioms Anchor.to_original

end ZwsAudit.Anchor
end
