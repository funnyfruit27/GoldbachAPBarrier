import ZwsCheckGridTier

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


theorem short (hj : 32 ≤ j) :
    ∀ᶠ n : ℕ in atTop, ((lengths n).card:ℝ) ≤ (n:ℝ)^(1/(4*(j:ℝ))) := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  filter_upwards [Hinge.slow 3 1 (by positivity : 0 < 1/(4*(j:ℝ))),Box.log_high 1]
    with n hh hl
  have hz := Nat.floor_le (by linarith : 0 ≤ 2*Real.log n)
  rw [lengths,card_range,Nat.cast_add,Nat.cast_one]
  rw [pow_one] at hh
  linarith only [hh,hl,hz]

theorem short_error (hj : 32 ≤ j) :
    ∀ᶠ n : ℕ in atTop, (lengths n).card * ((n:ℝ)^(1/(4*(j:ℝ))) * (n:ℝ)^(1-1/(j:ℝ))) ≤
      (n:ℝ)^(1-1/(2*(j:ℝ))) := by
  filter_upwards [short hj,eventually_ge_atTop 1] with n hh hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤
    (n:ℝ)^(1/(4*(j:ℝ))) * (n:ℝ)^(1-1/(j:ℝ)))).trans_eq ?_
  rw [← Real.rpow_add hp,← Real.rpow_add hp]
  congr 1
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  field_simp
  ring

#print axioms short_error

end ZwsAudit.Grid
end
