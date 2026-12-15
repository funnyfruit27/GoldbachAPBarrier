import ZwsCheckMirrorProfile

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

theorem by_jumps (u : f n = 0) (w : ℕ → ℂ) :
    ∑ j ∈ row n, f j * w j = ∑ i ∈ range n, jump f i * ∑ j ∈ Icc 1 i, w j := by
  have e (i : ℕ) (hi : i ∈ range n) : ∑ j ∈ Icc 1 i, w j =
      ∑ j ∈ row n, if j ≤ i then w j else 0 := by
    have t := mem_range.mp hi
    rw [← sum_filter]
    congr 1
    ext j
    simp only [row,mem_filter,mem_Icc]
    omega
  calc
    _ = ∑ j ∈ row n, ∑ i ∈ range n, jump f i * (if j ≤ i then w j else 0) := by
      refine sum_congr rfl fun j hj => ?_
      have h := mem_Icc.mp hj
      have h' : (range n).filter (j ≤ ·) = Ico j n := by
        ext i; simp [and_comm]
      simp_rw [mul_ite,mul_zero]
      rw [←sum_filter,h',←sum_mul]
      have t : ∑ i ∈ Ico j n, jump f i = f j := by
        unfold jump
        have z := sum_Ico_sub f (show j ≤ n by omega)
        rw [sum_sub_distrib,u] at z
        rw [sum_sub_distrib,←neg_sub, z]
        ring
      rw [t]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i hi => by rw [e i hi,mul_sum]

theorem wave_jumps (u : f n = 0) (x : ℝ) :
    wave n f x = ∑ i ∈ range n, jump f i * mainExpSum i x :=
  by_jumps u (fun j => e (x*j))

theorem response_jumps (u : f n = 0) (x : ℝ) :
    response n f x = ∑ i ∈ range n, jump f i * primeExpSum i x := by
  simpa [response,wave,primeExpSum,liftΛ,expSum,mul_assoc] using
    by_jumps u (fun j => (Λ j:ℂ) * e (x*j))

theorem variation_bound (f : ℕ → ℂ) (b : ℕ → ℂ)
    (h : ∀ i ∈ range n, jump f i ≠ 0 → ‖b i‖ ≤ t) :
    ‖∑ i ∈ range n, jump f i * b i‖ ≤ variation n f * t := by
  unfold variation
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  by_cases v : jump f i = 0
  · simp [v]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h i hi v) (norm_nonneg _)

theorem wave_bound (u : f n = 0) (x : ℝ) : ‖wave n f x‖ ≤ variation n f * n := by
  rw [wave_jumps u]
  apply variation_bound
  intro i hi _
  exact (norm_mainExpSum_le i x).trans (by exact_mod_cast (mem_range.mp hi).le)

theorem wave_tail (u : f n = 0) (h : 0 < |x|) (l : |x| ≤ 1/2) :
    ‖wave n f x‖ ≤ variation n f * (1/(2*|x|)) := by
  rw [wave_jumps u]
  exact variation_bound _ _ fun _ _ _ => norm_mainExpSum_le_inv_two_abs _ h l

theorem response_bound (u : f n = 0) (x : ℝ) :
    ‖response n f x‖ ≤ variation n f * (6*n) := by
  rw [response_jumps u]
  apply variation_bound
  intro i hi _
  exact (norm_primeExpSum_le (Nat.cast_nonneg i) x).trans (by gcongr;exact (mem_range.mp hi).le)

#print axioms by_jumps
#print axioms wave_tail
#print axioms response_bound

end ZwsAudit.Mirror
end
