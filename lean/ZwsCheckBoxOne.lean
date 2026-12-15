import ZwsCheckBoxPrimes

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Box
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ} {ι : Type} [Fintype ι]

open GoldbachProgression

theorem sharp_single (g : Global) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n q j : ℕ} [NeZero q], 1 ≤ Real.log n → 2 ≤ j → j ≤ n → q ≤ n →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖tpsi χ j‖ ≤ K * Real.sqrt j * Real.log n^2 := by
  obtain ⟨C,hC,ht⟩ := twists g
  refine ⟨2+9*C,by positivity,?_⟩
  intro n q j _ hn h1 h2 h3 χ hχ
  have hx : 2 ≤ (j:ℝ) := by exact_mod_cast h1
  have hy : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hj := Real.log_le_log (by linarith : (0:ℝ)<j) (Nat.cast_le.mpr h2)
  have hq := Real.log_le_log (by linarith : (0:ℝ)<q) (Nat.cast_le.mpr h3)
  have hl : Real.log (2 * (q:ℝ) * j) ≤ 3 * Real.log n := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    linarith only [hj,hq,Real.log_le_log (by norm_num : (0:ℝ) < 2) hx]
  have h0 := Real.log_nonneg (show 1 ≤ 2*(q:ℝ)*j by nlinarith)
  have h4 := ht q χ j h1
  rw [principalMainTerm,ite_eq_right hχ,sub_zero] at h4
  have h5 := (norm_le_norm_sub_add (tpsi χ j) (twistedVonMangoldt χ j)).trans
    (add_le_add (no_powers χ (by omega)) h4)
  have h6 := mul_le_mul_of_nonneg_left (show Real.log j ≤ Real.log n ^ 2 by nlinarith only [hj,hn])
    (show 0 ≤ 2 * Real.sqrt j by positivity)
  have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hl 2)
    (show 0 ≤ C * Real.sqrt j by positivity)
  exact h5.trans ((add_le_add h6 h7).trans_eq (by ring))

def GoodSingle (K : ℝ) : Prop :=
  ∀ {n q a b : ℕ} [NeZero q], 1 ≤ Real.log n → 2 ≤ a → a ≤ b → b ≤ n → q ≤ n →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖oneSum χ a b‖ ≤ Real.sqrt b * (K * Real.log n^2)

theorem good_single (g : Global) : ∃ K : ℝ, 0 < K ∧ GoodSingle K := by
  obtain ⟨C,hC,h⟩ := sharp_single g
  refine ⟨2*C,by positivity,?_⟩
  intro n q a b _ hn ha hab hb hq χ hχ
  have h1 := h hn (ha.trans hab) hb hq χ hχ
  have h2 := h hn ha (hab.trans hb) hq χ hχ
  have h3 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hab : (a:ℝ)≤b)) hC.le)
    (sq_nonneg (Real.log n))
  rw [one_diff χ hab]
  exact (norm_sub_le _ _).trans ((add_le_add h1 (h2.trans h3)).trans_eq (by ring))

#print axioms sharp_single
#print axioms good_single

end ZwsAudit.Box
end
