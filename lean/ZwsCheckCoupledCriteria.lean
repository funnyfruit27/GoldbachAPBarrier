import ZwsCheckCoupledBounds

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Coupled
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def Remaining : Prop :=
  ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
    ∃ F : Tiles, lawful n F ∧ limitMass n < collect n (asymPrice D n) F

def Whole : Prop :=
  ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
    limitMass n + asymPrice D n < recoveryValue n (start n) (stop n)

theorem single (n : ℕ) : lawful n {(start n,stop n)} := by
  constructor
  · intro w hw
    obtain rfl := mem_singleton.mp hw
    exact full n
  intro x hx y hy hxy
  have hx' := mem_singleton.mp (show x ∈ ({(start n,stop n)} : Tiles) from hx)
  have hy' := mem_singleton.mp (show y ∈ ({(start n,stop n)} : Tiles) from hy)
  exact (hxy (hx'.trans hy'.symm)).elim

theorem all_of_whole (h : Whole) : Remaining := by
  intro D hD
  filter_upwards [h D hD] with n hv ev hg
  refine ⟨{(start n,stop n)},single n,?_⟩
  rw [collect,sum_singleton,positive]
  exact lt_of_lt_of_le (lt_sub_iff_add_lt.mpr (hv ev hg)) (le_max_right ..)

theorem of_actual (g : Global) (h : Quint.Actual) : Whole := by
  obtain ⟨C,hC,he⟩ := compare_all g
  intro D hD
  filter_upwards [he,h (D+C) (by positivity),eventually_ge_atTop 1] with n hr ha hn ev hg
  have h1 := (abs_le.mp (hr _ _ (full n))).2
  rw [total_pair hn] at h1
  have h2 : asymPrice (D+C) n < n*(centralMass n - ZwsAudit.threshold n) := ha ev hg
  have h3 : asymPrice (D+C) n = asymPrice D n + asymPrice C n := by unfold asymPrice; ring
  rw [limitMass]
  linarith only [h1,h2,h3]

theorem escape (g : Global) (h : Remaining) :
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → ZwsAudit.threshold n < centralMass n := by
  obtain ⟨C,hC,he⟩ := under_miss g
  filter_upwards [he,h C hC] with n h1 h2 ev hg
  obtain ⟨F,hf,hb⟩ := h2 ev hg
  exact lt_of_not_ge (fun hc => hb.not_ge ((h1 hc).1 F hf))

theorem bridge (g : Global) (h : Remaining) : Sieve.Original :=
  Sieve.goal_of_escape (escape g h)

#print axioms single
#print axioms all_of_whole
#print axioms of_actual
#print axioms escape
#print axioms bridge

end ZwsAudit.Coupled
end
