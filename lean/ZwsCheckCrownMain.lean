import ZwsCheckCrownSparse

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Crown
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem necessary (g : Global) (h : Twins.Lower) : Remaining := by
  obtain ⟨δ,hd,h0⟩ := h
  obtain ⟨C,_,hh⟩ := uniform g
  intro B _
  obtain ⟨i,h1,h2⟩ := ((rate_small (B+C) hd).and (eventually_ge_atTop 30)).exists
  refine ⟨i,h2,Eventually.frequently ?_⟩
  filter_upwards [hh i h2] with j hj
  filter_upwards [hj,h0,eventually_ge_atTop 2] with n h3 h4 hn ev hg
  refine ⟨_,_,screen_bound _,screen_bound _,?_⟩
  have h5 := (abs_le.mp (h3 ev _ _ (full n) _ _ (screen_bound _) (screen_bound _))).2
  rw [total_pair (by omega : 1 ≤ n)] at h5
  linarith only [h5,h4 ev hg,mul_le_mul_of_nonneg_right h1.le (capacity_nonneg hn ev)]

theorem strength (g : Global) : Remaining ↔ Twins.Lower :=
  ⟨lower g,necessary g⟩

theorem escape (g : Global) (h : Remaining) :
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → ZwsAudit.threshold n < centralMass n := by
  obtain ⟨δ,hd,he⟩ := lower g h
  filter_upwards [he,mass_decays hd] with n hh ht ev hg
  have hx := (ht ev).trans_le (hh ev hg)
  exact lt_of_mul_lt_mul_left hx (Nat.cast_nonneg n)

theorem bridge (g : Global) (h : Remaining) : Sieve.Original :=
  Sieve.goal_of_escape (escape g h)

#print axioms necessary
#print axioms strength
#print axioms escape
#print axioms bridge

end ZwsAudit.Crown
end
