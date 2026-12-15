import ZwsCheckSandwich

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! A single true-pair lower bound gives simultaneous estimates for all
t in (0,1/32] and all integer powers at least four. -/

def plentiful (N : ℕ) := sigma N * N / 1280000 < (hits N).card * Real.log N ^ 2

def stable (N : ℕ) : Prop :=
  (∀ t : ℝ, 0 < t → t ≤ 1/32 →
    H N/40000000 < lower N t ∧ priceBudget N < 2*lower N t) ∧
  (∀ j : ℕ, 4 ≤ j →
    H N/40000000 < filteredNet j N ∧ priceBudget N < 2*filteredNet j N) ∧
  threshold N < centralMass N

theorem base_target (n : 1024 ≤ N) (w : plentiful N) :
    93/1000000000 * H N < both N := by
  have v : 1 < (N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have g := Real.log_pos v
  have z : 0 < singularSeries N * N := mul_pos (singularSeries_pos _) (by linarith)
  rw [plentiful,sigma_eq] at w
  rw [H,scale,paired n,←mul_div_assoc,div_lt_iff₀ (by positivity)]
  have y := mul_lt_mul_of_pos_right w (mul_pos c_pos b_pos)
  norm_num [c,b,gap] at y ⊢
  linarith only [y,z]

theorem small_budget (h : 10 ≤ Real.log N) (v : 0 < H N) :
    priceBudget N < 2*(H N / 40000000) := by
  have w : 100 ≤ k N := by
    have a₀ : (100:ℝ) ≤ Real.log N^2 := by nlinarith
    exact le_trans (Nat.le_floor (by simpa using a₀)) (le_max_right _ _)
  have y : (100:ℝ) ≤ k N := by exact_mod_cast w
  have u := kp N
  rw [priceBudget,div_lt_iff₀ (by positivity)]
  linarith only [v,mul_le_mul_of_nonneg_left y v.le]

theorem two_stable :
    ∀ᶠ N : ℕ in evenInfinity, plentiful N → stable N := by
  have u : ∀ᶠ N : ℕ in evenInfinity, 10 ≤ Real.log N :=
    (Sampling.log_nat_top.eventually (eventually_ge_atTop 10)).filter_mono inf_le_left
  filter_upwards [eventually_even_ge 1024,u,absolute_ceiling] with N n l v
  intro h
  have a₁ := base_target n h
  have z := H_pos (show 1<N by omega)
  have v₁ := v.2
  have v₂ : 0 ≤ negativeMass N := sum_nonneg fun _ _ => le_max_right ..
  have k₀ := small_budget l z
  have test : ∀ t : ℝ, 0 < t → t ≤ 1/32 →
      H N/40000000 < lower N t ∧ priceBudget N < 2 * lower N t := by
    intro t h₁ h₂
    have u₀ := (blend_bound n h₁ (by linarith)).2
    have u₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₁.le h₂ 4) v₂
    constructor <;> linarith only [a₁,z,v₁,u₀,u₁,k₀]
  refine ⟨test,?_,criterion (t:=1/32) n l (by norm_num) (by norm_num)
    (test (1/32) (by norm_num) le_rfl).2⟩
  intro j g
  have u₀ := (filter_bounds n (show j≠0 by omega)).2
  have u₁ := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/64) (by norm_num) g) v₂
  constructor <;> linarith only [a₁,z,v₁,u₀,u₁,k₀]

#print axioms two_stable

end ZwsAudit.Nine
end
