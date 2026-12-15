import ZwsCheckSieveProgression

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ}

def mainTerm (n a b : ℕ) := expected a b / Real.log n
def gain : ℝ := 1/1280
def scale (n : ℕ) : ℝ := (n:ℝ)/Real.log n ^ (1+gain)

theorem expected_range (hw : Window n a b) : 0 ≤ expected a b ∧ expected a b ≤ n := by
  unfold expected
  constructor
  · exact sub_nonneg.mpr (by exact_mod_cast hw.sorted)
  · exact (sub_le_self _ (Nat.cast_nonneg a)).trans (by exact_mod_cast hw.ab.2.2)

theorem main_nonneg (hw : Window n a b) : 0 ≤ mainTerm n a b :=
  div_nonneg (expected_range hw).1 (Real.log_natCast_nonneg n)

theorem main_bound (hw : Window n a b) (hq : 1 ≤ q) :
    expected a b * localMass n q ≤ n := by
  have h : 0 ≤ expected a b := (expected_range hw).1
  refine (mul_le_of_le_one_right h ?_).trans (expected_range hw).2
  unfold localMass
  split
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.mpr hq)
  · exact zero_le_one

theorem unweight {K u v M : ℝ} (h0 : 0 ≤ u) (hK : 0 < K)
    (hx : 8 ≤ x) (hy : 0 ≤ y) (hM : M ≤ y)
    (h1 : (x-1)*u ≤ v) (h2 : v ≤ x*u)
    (h3 : |v-M| ≤ K*y/x) :
    |u-M/x| ≤ (3*K+2)*y/x^2 := by
  have hp : 0 < x := by linarith
  rw [abs_le] at h3
  have h4 : K*y/x ≤ K*y := div_le_self (by positivity) (by linarith)
  have hu : u ≤ 2*(K+1)*y/x := by
    rw [le_div_iff₀ hp]
    nlinarith [h3.2]
  have he : u-M/x = (x*u-M)/x := by field_simp
  rw [he, abs_div,abs_of_pos hp,sq,← div_div,
    div_le_div_iff_of_pos_right hp,abs_le]
  constructor
  · have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show K ≤ 3*K+2 by linarith) hy) hp.le
    linarith [h3.1]
  · simp only [div_eq_mul_inv] at h3 hu ⊢
    linarith [h3.2]

theorem count_ap : ∃ K : ℝ, 0 < K ∧ ∀ {n a b : ℕ}, Window n a b →
    ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ Real.log n →
    |AP n (samples a b) (fun _ => 1) q - mainTerm n a b * localMass n q| ≤ K * scale n := by
  obtain ⟨K,hK,h⟩ := sw_ap
  refine ⟨3*K+2, by positivity, ?_⟩
  intro n a b hw q hq hx
  obtain ⟨h1,h2⟩ := log_comparison hw q
  have h3 := h hw q hq hx
  have h0 : 0 ≤ AP n (samples a b) (fun _ => 1) q := sum_nonneg fun _ _ => zero_le_one
  have ht := hw.high
  rw [mainTerm, div_mul_eq_mul_div, scale, ← mul_div_assoc]
  refine (unweight h0 hK ht (Nat.cast_nonneg n) (main_bound hw hq) h1 h2 h3).trans ?_
  refine div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith) _) ?_
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [gain])

#print axioms unweight
#print axioms count_ap

end ZwsAudit.Sieve
end
