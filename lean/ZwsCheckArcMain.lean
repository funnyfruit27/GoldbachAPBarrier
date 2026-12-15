import ZwsCheckArcRange

noncomputable section
open SpectralChen Finset Filter LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Arc
open ZwsAudit.Windows
variable {N X m n p q j r A M J Y : ℕ} {t x y : ℝ}

open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped ArithmeticFunction.Moebius
variable {ε : ℝ} {B : ℕ}

theorem uniform_major (u : 0 < ε) (hB : 1 ≤ B) (b : 2*budget/ε ≤ B) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ n Y M : ℕ, Even n → X ≤ n → n ≤ 2*X → X ≤ Y → Y ≤ 2*X →
    Real.log X ^ B ≤ M → (M:ℝ) ≤ Real.log X ^ A →
    ‖major X n M Y - (model X n:ℂ)‖ ≤ ε * singularSeries n * X := by
  let K := 2*A+1
  filter_upwards [siegelWalfisz_primeExpSum_log_saving siegelWalfisz A K,
    log_geometry A, Sampling.log_nat_top.eventually (eventually_ge_atTop 2),
    Sampling.log_nat_top.eventually (eventually_ge_atTop (28/ε)),
    (Real.tendsto_log_atTop.comp Sampling.log_nat_top).eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with X hw geo hL hε hl hX n Y M ev a d y z v w
  have hL₁ : 1 ≤ Real.log X := by linarith
  have hL₀ : 0 < Real.log X := by linarith
  have hln := hL₁.trans (log_range hX hL a d).1
  have hm : 2 ≤ M := by
    have g : 2 ≤ (M:ℝ) := hL.trans ((le_self_pow₀ hL₁ (by omega : B≠0)).trans v)
    exact_mod_cast g
  have hd : 0 ≤ (X:ℝ)/Real.log X ^ K := by positivity
  have hi := compare_major (show 1≤n by omega) ev hln (show 1≤X by omega) hm (geo M w) y z hd
    (fun q hq a ha α hα => hw M (by omega) w q hq a ha α
      (subarc (by omega : 0<X) y (by omega : 0<M) (mem_Icc.mp hq).1 a hα))
  have h₁ : 14*(M:ℝ)^2 * (X/Real.log X ^ K) ≤ (ε/2) * singularSeries n * X := by
    have p : (M:ℝ)^2 ≤ Real.log X ^ (2*A) := by rw [mul_comm 2 A,pow_mul];gcongr
    have q : 14/Real.log X ≤ ε/2 := by
      rw [div_le_iff₀ u] at hε
      rw [div_le_iff₀ hL₀]
      linarith only [hε]
    calc
      _ ≤ 14 * Real.log X ^ (2*A) * (X/Real.log X ^ K) := by gcongr
      _ = 14/Real.log X * X := by dsimp [K];rw [pow_succ]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (q.trans (le_mul_of_one_le_right
        (by positivity) (singularSeries_lower n))) (Nat.cast_nonneg X)
  exact hi.trans ((add_le_add h₁ (cost_cut hX hL hl a d hB v u b)).trans_eq (by ring))

theorem uniform_major_all (u : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ A : ℕ, ∀ᶠ X : ℕ in atTop, ∀ n Y M : ℕ,
    Even n → X ≤ n → n ≤ 2*X → X ≤ Y → Y ≤ 2*X →
    Real.log X ^ B ≤ M → (M:ℝ) ≤ Real.log X ^ A →
    ‖major X n M Y - (model X n:ℂ)‖ ≤ ε * singularSeries n * X := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*budget/ε)] with B a b
  exact uniform_major u a b

#print axioms uniform_major_all

end ZwsAudit.Arc
end
