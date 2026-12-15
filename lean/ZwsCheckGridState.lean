import ZwsCheckGridLocal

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


theorem state (g₀ : Global) (hj : 32 ≤ j) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D₀ : ℝ, 2*Real.log n^2 ≤ D₀ →
      State n j D₀ (1/j) (1/4-2/j) (1/j) (4+64/j) := by
  have h : (32:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < (j:ℝ) := by linarith
  have ht : 0 < 1/4 - 2/(j:ℝ) := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  have hy : 1/4 - 2/(j:ℝ) < 1/4 := sub_lt_self _ (by positivity)
  filter_upwards [Box.uniform g₀ hj,
    Box.ready (U:=∅) (by simp [primes]) ht hy,Box.log_high 4,
    Box.log_high (2/Real.log (1+1/(j:ℝ))),eventually_ge_atTop 2] with
    n hu hr hl hq hn ev D₀ hd
  exact ⟨⟨by omega,hl,hd,by positivity,hq⟩,hu ev,(hr ev).2.2.2,by positivity,hn,ev⟩

theorem compare_coeff (ev : Even n) (hn : 2 ≤ n) (hj : 32 ≤ j) :
    factor n (1/j) (4+64/j) ≤ sigma n * (4+128/j) := by
  have h : (32:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < (j:ℝ) := by linarith
  rw [factor,mul_comm _ (sigma n),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (sigma_ge hn ev))
  field_simp
  nlinarith

#print axioms state
#print axioms compare_coeff

end ZwsAudit.Grid
end
