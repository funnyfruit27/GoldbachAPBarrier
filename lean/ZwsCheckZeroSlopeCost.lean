import ZwsCheckZeroSlopePrime

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem line_powers (hr : 1 ≤ r) (hh : r ≤ n/u) (hu : 2 ≤ u) (a b d : ℕ) :
    |line n a b u r d Λ - line n a b u r d theta| ≤
      2 * Real.sqrt (n/r:ℕ) * Real.log (n/r:ℕ) := by
  have hm : u ≤ n/r := (Nat.le_div_iff_mul_le hr).mpr (by
    rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by omega : 0 < u)).mp hh)
  have hx : zone n a b u r ⊆ Icc 1 (n/r) := by
    intro s hs
    have h := zone_limit hs
    exact mem_Icc.mpr ⟨by omega,h.2⟩
  rw [line,line,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (excess_sum (by omega : 1 ≤ n/r)))
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hx fun _ _ _ => excess_pos _)
  intro s _
  rw [← sub_mul,← excess,abs_mul,abs_of_nonneg (excess_pos _)]
  exact mul_le_of_le_one_right (excess_pos _) (by unfold bit; split <;> norm_num)

def lineCost (n r : ℕ) (K : ℝ) :=
  (2*K+3) * Real.sqrt (n/r:ℕ) * Real.log n ^ 2

theorem short_ineq (hK : 0 ≤ K) (hx : 1 ≤ x) (hy : 1 ≤ y) (ht : x ≤ t) :
    2 * y * x + (t + 2*K * (y*x^2)) ≤ (2*K+3)*y*t^2 := by
  have h1 : x ≤ t^2 := by nlinarith
  have h2 : x^2 ≤ t^2 := by nlinarith
  have h3 : t ≤ y*t^2 := by nlinarith [mul_le_mul_of_nonneg_right hy (sq_nonneg t)]
  have h4 : y*x ≤ y*t^2 := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h5 : K*(y*x^2) ≤ K*(y*t^2) := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h2 (by linarith)) hK
  linarith

theorem line_regular (hw : Window n a b) (hr : 1 ≤ r) (hh : r ≤ n/u)
    (hc : r.Coprime n) (hd : 1 ≤ d) (hm : d ≤ u) (hgood : d.Coprime (n*r))
    (h : GoodTheta K) (hK : 0 ≤ K) (hu : 2 ≤ u) (hl : 1 ≤ Real.log u) :
    |line n a b u r d Λ - width n a b u r / d.totient| ≤ lineCost n r K := by
  have hm' : u ≤ n/r := (Nat.le_div_iff_mul_le hr).mpr (by
    rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by omega : 0 < u)).mp hh)
  have hm1 : (1:ℝ) ≤ (↑(n/r:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ n/r)
  have hl' := hl.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < u)) (Nat.cast_le.mpr hm'))
  have hx := Real.log_le_log (by linarith : (0:ℝ)<(↑(n/r:ℕ):ℝ)) (Nat.cast_le.mpr (Nat.div_le_self n r))
  have hg : 1 ≤ Real.sqrt (n/r:ℕ) := by simpa using Real.sqrt_le_sqrt hm1
  have ht := seq_prime_est hw hr hc hd hm hgood h hK hu hl'
  exact (abs_sub_le _ _ _).trans ((add_le_add (line_powers hr hh hu a b d) ht).trans
    (short_ineq hK hl' hg hx))

theorem line_ready (hw : Window n a b) (hr : 1 ≤ r) (hh : r ≤ n/u)
    (hc : r.Coprime n) (hd : 1 ≤ d) (hm : d ≤ Q) (hQu : Q ≤ u)
    (h : GoodTheta K) (hK : 0 ≤ K) (hu : 2 ≤ u) (hl : 1 ≤ Real.log u) :
    |mob d * d * line n a b u r d Λ - width n a b u r * primeClean (n*r) d| ≤
      Q * lineCost n r K := by
  by_cases hgood : d.Coprime (n*r)
  · have hf := line_regular hw hr hh hc hd (hm.trans hQu) hgood h hK hu hl
    rw [primeClean,clean,ite_eq_left hgood,show width n a b u r * (mob d * ((d:ℝ)/d.totient)) =
      mob d * d * (width n a b u r / d.totient) by ring,← mul_sub,abs_mul]
    exact mul_le_mul (by
      rw [abs_mul,Nat.abs_cast]
      exact (mul_le_of_le_one_left (by positivity) (mob_le d)).trans (Nat.cast_le.mpr hm))
      hf (abs_nonneg _) (by positivity)
  have he : line n a b u r d Λ = 0 := by
    exact sum_eq_zero fun s hs => by rw [bad_slope hw hr hs hgood,mul_zero]
  rw [primeClean,clean,ite_eq_right hgood,he,mul_zero,zero_mul,mul_zero,sub_zero,abs_zero]
  unfold lineCost
  positivity

#print axioms line_powers
#print axioms line_regular
#print axioms line_ready

end ZwsAudit.Zero
end
