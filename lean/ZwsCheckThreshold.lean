import ZwsCheckLow
import ZwsCheckApply

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! Low nonprincipal modes are negligible on the scale of the sufficient score. -/

def goal (N : ℕ) := total N / (1000 * (k N : ℝ))

theorem goal_lower (n : 1 < N) (l : 1 ≤ Real.log N)
    (z : floorScore * H N < total N) :
    N/(2000000* Real.log N^4) ≤ goal N := by
  have x : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt n
  have u : 0 < Real.log N := zero_lt_one.trans_le l
  have v := kp N
  have h : (k N:ℝ) ≤ Real.log N ^ 2 := by
    unfold k
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (one_le_pow₀ l) (Nat.floor_le (sq_nonneg _))
  have a₁ := mul_le_mul_of_nonneg_right (singularSeries_lower N) x.le
  unfold floorScore H scale at z
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity)] at z
  have b₁ : (N:ℝ) ≤ 2000 * total N * Real.log N^2 := by
    linarith only [a₁,z,x]
  rw [goal,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h x.le,
    mul_le_mul_of_nonneg_right b₁ (sq_nonneg (Real.log N))]

theorem negligible (u : SmallCharacterInput) {C A ε : ℝ}
    (c₀ : 0 ≤ C) (a₀ : 0 ≤ A) (ep : 0 < ε) :
    ∀ᶠ N : ℕ in evenInfinity, ∀ f, light N C A f → ‖mixed N f‖ < ε * goal N := by
  obtain ⟨K,v,w⟩ := light_bound u c₀ a₀
  have p : ∀ᶠ N : ℕ in evenInfinity, max 1 (2000000*K/ε) < Real.log N :=
    (Sampling.log_nat_top.eventually (eventually_gt_atTop _)).filter_mono inf_le_left
  filter_upwards [published_floor,p,eventually_even_ge 3] with N h t n
  intro f y
  obtain ⟨d,e₁⟩ := max_lt_iff.mp t
  have l := zero_lt_one.trans d
  have g := goal_lower (show 1<N by omega) d.le h
  have x : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have j := (div_lt_iff₀ ep).mp e₁
  refine (w N n f y).trans_lt (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left g ep.le))
  rw [←mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right j (by positivity : 0 < (N:ℝ)*Real.log N^4)]

#print axioms goal_lower
#print axioms negligible

end ZwsAudit
end
