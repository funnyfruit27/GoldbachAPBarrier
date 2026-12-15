import ZwsCheckMirrorMany

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

/- The two exponential sums in this section contain only true primes.
Both coefficients refer to the original input array f. -/
def liftθ (f : ℕ → ℂ) (i : ℕ) := f i * (theta i:ℂ)
def primeWave (n : ℕ) (f : ℕ → ℂ) (x : ℝ) := wave n (liftθ f) x
def productθ (n : ℕ) (f : ℕ → ℂ) (x : ℝ) :=
  primeWave n f x * primeWave n (dual n f) x * e (-x*n)
def primeFull (n : ℕ) (f : ℕ → ℂ) := ∑ i ∈ row n, ‖f i‖^2 * (theta i * theta (n-i))
def primeMajor (n M : ℕ) (f : ℕ → ℂ) := majorArcIntegral (productθ n f) M ((n:ℝ)/M)
def primeMinor (n M : ℕ) (f : ℕ → ℂ) := minorArcIntegral (productθ n f) M ((n:ℝ)/M)

theorem continuous_theta (n : ℕ) (f : ℕ → ℂ) : Continuous (productθ n f) :=
  ((continuous_wave n _).mul (continuous_wave n _)).mul
    (continuous_e.comp (continuous_neg.mul continuous_const))

theorem periodic_theta (n : ℕ) (f : ℕ → ℂ) : Function.Periodic (productθ n f) 1 := by
  have he : Function.Periodic (fun α : ℝ => e (-α*n)) 1 := by
    simpa only [Int.cast_neg,Int.cast_natCast,mul_neg,neg_mul] using e_periodic_mul_int (-(n:ℤ))
  exact ((periodic_expSum _ _).mul (periodic_expSum _ _)).mul he

theorem reconstruct_theta (n : ℕ) (f : ℕ → ℂ) :
    representationIntegral (productθ n f) = (primeFull n f : ℂ) := by
  unfold representationIntegral productθ primeWave wave
  rw [integral_expSum_mul_expSum_mul_e_neg]
  unfold primeFull
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun i hi => ?_
  have v := mem_Icc.mp hi
  have w : n-i ∈ row n := row_flip hi
  simp_rw [show ∀ j : ℕ, i+j=n ↔ j=n-i from fun j => by omega]
  rw [sum_ite_eq',ite_eq_left w]
  unfold liftθ dual
  rw [show n-(n-i) = i by omega]
  push_cast
  rw [show f i * (theta i:ℂ) * (conj (f i) * (theta (n-i):ℂ)) =
    f i * conj (f i) * (theta i:ℂ) * (theta (n-i):ℂ) by ring,Complex.mul_conj']
  ring

theorem split_theta (hM : 1 ≤ M) (g : 2*(M:ℝ)^2 ≤ n) (f : ℕ → ℂ) :
    (primeFull n f:ℂ) = primeMajor n M f + primeMinor n M f := by
  obtain ⟨a,b⟩ := shape hM g
  rw [← reconstruct_theta]
  exact representationIntegral_eq_majorArcIntegral_add_minorArcIntegral_of_continuous
    (periodic_theta n f) (continuous_theta n f) a b

theorem theta_whole (n : ℕ) (f : ℕ → ℂ) :
    0 ≤ primeFull n f ∧ primeFull n f ≤ whole n f := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
    (mul_nonneg (prime_bounds i).1 (prime_bounds (n-i)).1),sum_le_sum fun i _ => ?_⟩
  have a := prime_bounds i
  have b := prime_bounds (n-i)
  exact mul_le_mul_of_nonneg_left (mul_le_mul a.2 b.2 b.1 (a.1.trans a.2)) (sq_nonneg _)

theorem size_profile (h : f n=0) (v : i ∈ row n) :
    ‖f i‖ ≤ variation n f := by
  have a : i ≤ n := by have := mem_Icc.mp v;omega
  have t : ∑ j ∈ Ico i n, jump f j = f i := by
    unfold jump
    have z := sum_Ico_sub f a
    rw [sum_sub_distrib,h] at z
    rw [sum_sub_distrib,←neg_sub,z]
    ring
  calc
    _ = ‖∑ j ∈ Ico i n, jump f j‖ := congrArg norm t.symm
    _ ≤ _ := (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) fun _ _ _ => norm_nonneg _)

theorem wave_diff (h : f n=0) (x : ℝ) :
    ‖response n f x - primeWave n f x‖ ≤ variation n f * (21 * Real.sqrt n) := by
  unfold response primeWave wave expSum
  rw [←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (high_sum n) (variation_nn ..))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [←sub_mul,liftΛ,liftθ,←mul_sub,←Complex.ofReal_sub,norm_mul,norm_e,mul_one,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (prime_bounds i).2)]
  exact mul_le_mul_of_nonneg_right (size_profile h hi) (higher_nonneg _)

#print axioms split_theta
#print axioms wave_diff

end ZwsAudit.Mirror
end
