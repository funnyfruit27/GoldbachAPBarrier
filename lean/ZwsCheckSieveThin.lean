import ZwsCheckSieveSplit

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ} {P : Finset ℕ} {v : ℝ}

theorem central_hits (hn : 1 < n) (hl : 10 ≤ Real.log n)
    (hc : centralMass n ≤ threshold n) :
    70000 * ((hits n).card:ℝ) * (k n : ℝ) * Real.log n ^ 2 ≤ sigma n * n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hk := kp n
  have hs : 0 < sigma n := by rw [sigma_eq]; exact singularSeries_pos n
  have hh := (central_from_count hn hl).trans hc
  rw [threshold, div_le_div_iff₀ hp (by positivity)] at hh
  have h := mul_le_mul_of_nonneg_right mass_upper (mul_pos hs hp).le
  linarith only [h,hh,mul_pos hs hp]

theorem hits_thin (hn : 1 < n) (hl : 10 ≤ Real.log n)
    (hc : centralMass n ≤ threshold n) :
    ((hits n).card:ℝ) ≤ sigma n * n / Real.log n ^ 2 := by
  have hk : 1 ≤ (k n : ℝ) := by
    norm_cast
    exact le_max_left _ _
  have h0 : 0 < Real.log n := by linarith
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (central_hits hn hl hc)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact le_trans (b:=((hits n).card:ℝ) * (1:ℝ)) (by simp)
    (by
      rw [mul_comm 70000,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) ≤ 70000 * k n) (Nat.cast_nonneg _))

theorem mid_width (hn : 72 ≤ n) : (n:ℝ) / 9 ≤ expected (n/2) (5*n/8) := by
  have h : (n:ℝ) + 9*(((n/2:ℕ)):ℝ) ≤ 9*(((5*n/8:ℕ)):ℝ) := by
    exact_mod_cast (show n + 9*(n/2) ≤ 9*(5*n/8) by omega)
  unfold expected
  linarith

theorem long_middle (hv : 0 < v) :
    ∀ᶠ n : ℕ in atTop, Even n → Window n (n/2) (5*n/8) ∧
      LongEnough n (n/2) (5*n/8) v := by
  have ht := (tendsto_rpow_atTop hv).comp logNatTop
  filter_upwards [eventually_ge_atTop 72, logNatTop.eventually (eventually_ge_atTop 8),
    ht.eventually (eventually_ge_atTop 9)] with n hn hl ht'
  intro he
  have he' := even_iff_two_dvd.mp he
  refine ⟨⟨by omega,hl,by omega,by omega,by omega⟩,?_⟩
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by norm_num) ht').trans (mid_width hn)

#print axioms central_hits
#print axioms hits_thin
#print axioms long_middle

end ZwsAudit.Sieve
end
