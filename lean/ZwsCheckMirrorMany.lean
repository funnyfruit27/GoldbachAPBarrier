import ZwsCheckMirrorLoss
import ZwsCheckMirrorVariation

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

def dominates (n m D : ℕ) (b : ℝ) (z : Fin m → ℂ) : Prop :=
  b * singularSeries n * width n m * strength m z ≤
    -(shade n (majorCut D n) (packet n m z)).re

theorem directions (C : ℕ) (δ : ℝ) (u : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ Real.log n ^ C →
        5000*(ZwsAudit.k n:ℝ) * δ * (bad n m δ).card ≤ m ∧
        ∀ z : Fin m → ℂ, avoids n m δ z → dominates n m D (1-δ-ε) z := by
  filter_upwards [weighted_minor u (2*C+1)] with D h
  filter_upwards [h,count_loss δ,size_m C,
    Sampling.log_nat_top.eventually (eventually_ge_atTop 64)] with n q c x l ev w m a r
  have b := x m r
  refine ⟨c w m a b,?_⟩
  intro z hz
  have y := (abs_le.mp (q ev _ (packet_support n m z) (tame_packet l a b r z))).1
  have t := exact_net hz
  rw [power_packet] at y t
  unfold dominates
  linarith only [t,y]

theorem all_k :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      16 * ZwsAudit.k n ≤ n ∧
      ∀ z : Fin (ZwsAudit.k n) → ℂ, dominates n (ZwsAudit.k n) D (999/1000) z := by
  filter_upwards [directions 2 (1/2000) (by norm_num : (0:ℝ)<1/2000)] with D h
  filter_upwards [h,size_m 2,Sampling.log_nat_top.eventually (eventually_ge_atTop 1)]
    with n h g l ev w
  obtain ⟨a,b⟩ := size_k l
  obtain ⟨c,v⟩ := h ev w _ a b
  have t : bad n (ZwsAudit.k n) (1/2000) = ∅ := by
    by_contra e
    have d : (1:ℝ) ≤ (bad n (ZwsAudit.k n) (1/2000)).card := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    linarith only [c,kp n,mul_le_mul_of_nonneg_left d (kp n).le]
  refine ⟨g _ b,fun z => ?_⟩
  rw [show (999:ℝ)/1000=1-1/2000-1/2000 by norm_num]
  exact v z (by rw [avoids,t]; simp)

theorem one_light_direction :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      (∃ z : Fin (ZwsAudit.k n) → ℂ, ¬dominates n (ZwsAudit.k n) D (999/1000) z) →
      threshold n < centralMass n := by
  filter_upwards [all_k] with D h
  filter_upwards [h] with n y ev g
  obtain ⟨z,w⟩ := g
  exact lt_of_not_ge fun t => w ((y ev t).2 z)

#print axioms directions
#print axioms all_k
#print axioms one_light_direction

end ZwsAudit.Mirror
end
