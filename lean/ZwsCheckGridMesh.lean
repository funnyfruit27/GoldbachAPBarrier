import ZwsCheckGridPower

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Grid
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap ZwsAudit.Box
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

variable {f g z : Fin k → ℕ} {D₀ : ℝ}


theorem coarse_enough (hj : 32 ≤ j) (hB : 3 ≤ B) (hl : 4 ≤ x) :
    2*x^2 ≤ x^B ∧ 4*x^(3*j) ≤ x^((B+2)*(4*j)) ∧
      (x^B*x+2)^(4*j) ≤ x^((B+2)*(4*j)) := by
  have hx : 1 ≤ x := by linarith
  have hp : 0 < x := by linarith
  have hq : 1 ≤ x^B := one_le_pow₀ hx
  have hh : 3*j+1 ≤ (B+2)*(4*j) := by
    have := Nat.mul_le_mul_right (4*j) (show 1 ≤ B+2 by omega)
    omega
  refine ⟨le_trans ?_ (pow_le_pow_right₀ hx hB),le_trans ?_ (pow_le_pow_right₀ hx hh),?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg x),sq_nonneg x]
  · rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq (mul_comm _ _)
  rw [pow_mul x (B+2),pow_add]
  have hx' : x+2 ≤ x^2 := by nlinarith
  have hs := mul_le_mul_of_nonneg_left hx' (pow_nonneg hp.le B)
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hs,hq]) _

theorem log_grid (g₀ : Global) (hj : 32 ≤ j) (hB : 3 ≤ B) :
    ∀ᶠ n : ℕ in atTop, Even n →
      Transfer n (Real.log n^B) (1/(2*j)) (4+128/j)
        (domain n (Real.log n^((B+2)*(4*j)))) := by
  filter_upwards [transport g₀ hj,Box.log_high 4,eventually_ge_atTop 2] with n hh hl hn ev
  obtain ⟨h1,h2,h3⟩ := coarse_enough hj hB hl
  exact (hh ev _ h1).weaken (fun _ => thresholds h2 h3) hn ev le_rfl

theorem choose_index (he : 0 < ε) :
    ∃ j : ℕ, 32 ≤ j ∧ 4+128/(j:ℝ) ≤ 4+ε := by
  obtain ⟨j,hj⟩ := exists_nat_gt (max (128/ε) 32)
  have h : (32:ℝ) < j := (le_max_right _ _).trans_lt hj
  have hp : 0 < (j:ℝ) := by linarith
  refine ⟨j,by exact_mod_cast h.le,add_le_add_right ((div_le_iff₀ hp).mpr ?_) _⟩
  rw [mul_comm]
  exact (div_le_iff₀ he).mp ((le_max_left _ _).trans hj.le)

#print axioms log_grid
#print axioms choose_index

end ZwsAudit.Grid
end
