import ZwsCheckCount

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! A sufficient amount of two-sided score on exactly the task's inner window. -/

def floorScore : ℝ := 1627/1000000
def share (N : ℕ) := total N / (1000 * (k N : ℝ)) ≤ both N

theorem kp (N : ℕ) : 0 < (k N:ℝ) := by
  have h : 0 < k N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  exact_mod_cast h

theorem from_share (hn : 1024 ≤ N) (g : 10 ≤ Real.log N)
    (z : floorScore * H N < total N) (u : share N) :
    threshold N < centralMass N := by
  have n : 1 < N := by omega
  have nr : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have v := kp N
  have m := singularSeries_pos N
  have l : 0 < Real.log N := by linarith
  have e₁ : c*b ≤ (3:ℝ)/50 := by norm_num [c,b,gap]
  unfold share at u
  rw [paired hn, div_le_iff₀ (by positivity)] at u
  have x : total N ≤ 60 * (k N : ℝ) * (hits N).card := by
    refine u.trans ?_
    have j := mul_le_mul_of_nonneg_left e₁ (Nat.cast_nonneg (α:=ℝ) (hits N).card)
    have j' := mul_le_mul_of_nonneg_right j (by positivity : 0 ≤ 1000 * (k N:ℝ))
    linarith only [j']
  unfold floorScore H scale at z
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity)] at z
  have y := z.trans_le (mul_le_mul_of_nonneg_right x (by positivity))
  apply lt_of_lt_of_le _ (central_from_count n g)
  rw [threshold,sigma_eq,div_lt_div_iff₀ (by positivity) nr]
  have s := mul_le_mul_of_nonneg_right mass_upper (mul_pos m nr).le
  linarith only [s,y,mul_pos m nr]

theorem scarce_overlap (hn : 1024 ≤ N) (g : 10 ≤ Real.log N)
    (z : floorScore * H N < total N) (u : centralMass N ≤ threshold N) :
    both N < total N / (1000 * (k N:ℝ)) :=
  lt_of_not_ge (fun j => (from_share hn g z j).not_ge u)

#print axioms from_share
#print axioms scarce_overlap

end ZwsAudit
end
