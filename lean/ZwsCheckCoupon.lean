import ZwsCheckKernel

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! The absent quadratic term pays for a further exact cancellation. -/

def topWeight (d : ℕ) : ℝ := 2*half d-1
def bottomWeight (d : ℕ) : ℝ := (16*(half d)^2-10*half d+1)/7

theorem half_step (n : ℕ) : half (n+1) = half n/2 := by
  rw [half_add]
  norm_num [half]
  ring

theorem top_tail (v : 2 ≤ d) : topWeight d ≤ 0 := by
  have a₁ : half d ≤ 1/2 := by
    simpa [half] using (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (show 1 ≤ d by omega))
  unfold topWeight
  linarith

theorem bottom_tail (v : 3 ≤ d) :
    0 ≤ bottomWeight d ∧ bottomWeight d ≤ 1/7 := by
  have a₁ : half d ≤ 1/8 := by
    have e₁ := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) v
    norm_num [half] at e₁ ⊢
    exact e₁
  have u := half_pos d
  unfold bottomWeight
  constructor
  · nlinarith only [mul_nonneg (by linarith : 0≤1-2*half d) (by linarith : 0≤1-8*half d)]
  · nlinarith only [mul_nonneg u.le (by linarith : 0≤10-16*half d)]

theorem bottom_sharp (v : 4 ≤ d) (a₀ : 0 ≤ t) (a₁ : t ≤ 1/4) :
    bottomWeight d * t^d ≤ t^4/16 := by
  rcases Nat.eq_or_lt_of_le v with e₁|e₁
  · subst d
    norm_num [bottomWeight,half]
    linarith
  have u : t ≤ 1 := by linarith
  have w := pow_le_pow_of_le_one a₀ u (show 5 ≤ d by omega)
  calc
    _ ≤ (1/7:ℝ)*t^5 := mul_le_mul (bottom_tail (by omega : 3 ≤ d)).2 w
      (pow_nonneg a₀ d) (by norm_num)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left a₁ (pow_nonneg a₀ 4),pow_nonneg a₀ 4]

theorem at_quartic (t : ℝ) : bottomWeight 4 * t^4 = t^4/16 := by
  norm_num [bottomWeight,half]
  ring

#print axioms bottom_sharp
#print axioms at_quartic

end ZwsAudit.Nine
end
