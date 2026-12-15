import ZwsCheckZeroUniform

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem near_admissible (i j : ℕ) (hij : j+12 ≤ i+i) :
    ∀ᶠ n : ℕ in atTop, family n (quarter n i) (Real.log n ^ (j+1)) := by
  filter_upwards [quarter_allowed i j hij,log_below i 2,log_below (j+1) 1,
    logNatTop.eventually (eventually_ge_atTop 1),eventually_restricted] with n hu hh hx hl hz
  rw [one_mul] at hx
  have hg := Real.log_natCast_nonneg n
  have hp : 0 < Real.log n := by linarith
  refine ⟨one_le_pow₀ hl,hx,?_,?_⟩
  · have he : 2*(gauge n:ℝ)^400 ≤ Real.sqrt (Real.sqrt n) / Real.log n ^ i := by
      rw [le_div_iff₀ (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (gauge n:ℝ)^400)
      refine le_trans (by linarith only [hm] :
        2*(gauge n:ℝ)^400 * Real.log n ^ i ≤ (gauge n:ℝ)^400 * gauge n) ?_
      rw [← pow_succ]
      exact (pow_le_pow_right₀ hz.large (by decide : 400+1 ≤ 1024)).trans (root_small n)
    have hf : Real.sqrt (Real.sqrt n) / Real.log n ^ i < (quarter n i:ℝ)+1 :=
      Nat.lt_floor_add_one _
    linarith only [he,hf,one_le_pow₀ hz.large (n:=400)]
  · rw [mul_assoc,← pow_add]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hl (by omega : 3+(j+1) ≤ j+12)) (sq_nonneg _)).trans hu.2

theorem on_quarter (g : Global) (i j : ℕ) (hij : j+12 ≤ i+i) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Upper n a b →
      |error n a b (quarter n i)| ≤ ε * tol n j := by
  obtain ⟨C,hC,h⟩ := uniform g
  filter_upwards [h,near_admissible i j hij,logNatTop.eventually (eventually_ge_atTop (C/ε))]
    with n hn hf hl
  intro ev a b hw
  refine (hn ev hw hf).trans ?_
  have hp : 0 < Real.log n := by linarith [hw.1.high]
  rw [div_le_iff₀ he] at hl
  refine (mul_le_mul_of_nonneg_right hl (by positivity :
    (0:ℝ) ≤ n / Real.log n ^ (j+1))).trans ?_
  rw [tol,pow_succ]
  exact le_of_eq (by field_simp)

theorem calibrated_difference (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Upper n a b →
    |centered n a b (quarter n 8) - primeSum n a b (quarter n 8) -
      expected a b * (sigma n - 1)| ≤ ε * tol n 4 := by
  have hh := half_pos he
  filter_upwards [on_quarter g 8 4 (by decide) hh,near_quarter g hh] with n h1 h2
  intro ev a b hw
  have ha := abs_le.mp (h1 ev hw)
  have hb := abs_le.mp (h2 hw)
  rw [abs_le,tol]
  unfold error tol at ha
  constructor <;> linarith only [ha,hb]

#print axioms near_admissible
#print axioms on_quarter
#print axioms calibrated_difference

end ZwsAudit.Zero
end
