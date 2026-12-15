import ZwsCheckCenterSat

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Center
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def Deficit (T ε : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
    remainder T n ≤ (3/4 - ε) * bench n

def Remaining : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧ T ≤ δ ∧ Deficit T ε

def PositiveDensity : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → c * bench n ≤ number n

theorem supply (g : Global) (he : 0 < ε)
    (h : ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧ T ≤ δ ∧ Deficit T ε) :
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → 4*ε*bench n ≤ number n := by
  obtain ⟨δ,hd,_,h1⟩ := asymptotic g (show 0 < ε/2 by positivity)
  obtain ⟨T,ht,hu,h2⟩ := h δ hd
  filter_upwards [h1 T ht hu,h2] with n hk hv ev hl
  linarith only [(abs_le.mp (hk ev)).1,hv ev hl]

theorem exact_strength (g : Global) : Remaining ↔ PositiveDensity := by
  constructor
  · rintro ⟨ε,he,h⟩
    exact ⟨4*ε,by positivity,supply g he h⟩
  rintro ⟨c,hc,h⟩
  have he : 0 < c/16 := by positivity
  obtain ⟨d,hd,_,h1⟩ := asymptotic g he
  refine ⟨c/16,he,fun δ hv => ⟨min δ d,by positivity,min_le_left _ _,?_⟩⟩
  filter_upwards [h,h1 (min δ d) (by positivity) (min_le_right _ _)] with n hn h2 ev hl
  linarith only [hn ev hl,(abs_le.mp (h2 ev)).2]

theorem escape (g : Global) (h : Remaining) :
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → ZwsAudit.threshold n < centralMass n := by
  obtain ⟨ε,he,hh⟩ := (exact_strength g).mp h
  filter_upwards [hh,miss (show 0<ε/2 by positivity),eventually_ge_atTop 72] with n h1 h2 hn ev hl
  by_contra! hc
  linarith only [h1 ev hl,h2 ev hc,mul_pos he (Hinge.bench_pos hn ev)]

theorem bridge (g : Global) (h : Remaining) : Sieve.Original :=
  Sieve.goal_of_escape (escape g h)

#print axioms supply
#print axioms exact_strength
#print axioms escape
#print axioms bridge

end ZwsAudit.Center
end
