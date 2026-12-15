import ZwsCheckCenterLip
import ZwsCheckCenterIntegrate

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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

open ZwsAudit.Cube (allowance ampl allowance_nn)

theorem continuity (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 1 < m → ∀ α β : ℝ,
      α ≤ 1 → β ≤ 1 → |α-β| ≤ δ →
      |Hinge.mark n (peak α) m - Hinge.mark n (peak β) m| ≤ ε * allowance n m 1 := by
  let T := (ε/(2*price))^2
  have hg := price_pos
  have ht : 0 < T := by unfold T;positivity
  have hu : 2 * (price * sqrt T) = ε := by
    rw [show T=(ε/(2*price))^2 from rfl,Real.sqrt_sq (by positivity)]
    field_simp
  obtain ⟨j,hj⟩ := choose_level ht
  have ha := Cube.ampl_pos j
  refine ⟨ε/(3*ampl j^3),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop j] with n hn hjn m hm α β h1 h2 h3
  rcases le_or_gt (coordinate n m.minFac) T with hx|hx
  · refine (abs_sub _ _).trans ((add_le_add (master_small hn hm hx h1)
      (master_small hn hm hx h2)).trans_eq ?_)
    rw [← two_mul,← mul_assoc,hu]
  have h4 := (le_div_iff₀ (by positivity : (0:ℝ)<3*ampl j^3)).mp h3
  refine (change_bound n (by omega : 0 < m) h1 h2).trans
    ((mul_le_mul_of_nonneg_right (count_paid hj hjn hx) (by positivity :
      0 ≤ 3 * |α-β|)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right h4 (allowance_nn n m 1)]

#print axioms continuity

end ZwsAudit.Center
end
