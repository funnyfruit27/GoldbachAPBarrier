import ZwsCheckQuintTotal

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quint
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def Beats (f : ℕ → ℝ) : Prop := ∀ D : ℝ, 0 < D →
  ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → asymPrice D n < f n

def Remaining := Beats excess

def Actual := Beats (fun n => n * (centralMass n - ZwsAudit.threshold n))

theorem quantitative (g : Global) : Remaining ↔ Actual := by
  obtain ⟨C,hC,h⟩ := estimate g
  constructor
  · intro hr D hD
    filter_upwards [h,hr (D+C) (by positivity),eventually_ge_atTop 16] with n h₁ h₂ hn ev hg
    have h3 := (abs_le.mp (h₁ ev)).1
    rw [excess_eq hn] at h3
    have h4 := h₂ ev hg
    have h5 : 0 ≤ asymPrice (D+C) n := by unfold asymPrice; positivity
    have h6 : asymPrice (D+C) n = asymPrice D n + asymPrice C n := by
      unfold asymPrice;ring
    change asymPrice D n < n * (centralMass n - ZwsAudit.threshold n)
    linarith only [h3,h4,h5,h6]
  intro hr D hD
  filter_upwards [h,hr (2*D+C) (by positivity),eventually_ge_atTop 16] with n h₁ h₂ hn ev hg
  have h3 := (abs_le.mp (h₁ ev)).2
  rw [excess_eq hn] at h3
  have h4 : asymPrice (2*D+C) n < n * (centralMass n - ZwsAudit.threshold n) := h₂ ev hg
  have h5 : asymPrice (2*D+C) n = 2*asymPrice D n + asymPrice C n := by
    unfold asymPrice;ring
  linarith only [h3,h4,h5]

theorem of_relative (he : 0 < ε)
    (h : ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → ε * limitMass n < excess n) :
    Remaining := by
  intro D hD
  filter_upwards [h,small hD he] with n h1 h2 ev hg
  exact (h2 ev).trans_lt (h1 ev hg)

theorem escape (g : Global) (h : Remaining) :
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → ZwsAudit.threshold n < centralMass n := by
  filter_upwards [(quantitative g).mp h 1 zero_lt_one] with n he ev hg
  have h1 : 0 ≤ asymPrice 1 n := by unfold asymPrice; positivity
  have h2 : 0 < (n:ℝ)*(centralMass n - ZwsAudit.threshold n) := h1.trans_lt (he ev hg)
  exact sub_pos.mp (pos_of_mul_pos_right h2 (by positivity))

theorem bridge (g : Global) (h : Remaining) : Sieve.Original :=
  Sieve.goal_of_escape (escape g h)

#print axioms quantitative
#print axioms of_relative
#print axioms escape
#print axioms bridge

end ZwsAudit.Quint
end
