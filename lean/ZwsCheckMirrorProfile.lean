import ZwsCheckArcEnd

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

/- Complex-valued profiles on the original central band. The two
responses use reflected samples of the *same* sequence Λ. -/
def band (n : ℕ) (f : ℕ → ℂ) :=
  ∀ i ≤ n, f i ≠ 0 → 3*n ≤ 8*i ∧ 8*i ≤ 5*n

def dual (n : ℕ) (f : ℕ → ℂ) (j : ℕ) := conj (f (n-j))
def jump (f : ℕ → ℂ) (i : ℕ) := f i - f (i+1)
def variation (n : ℕ) (f : ℕ → ℂ) : ℝ := ∑ i ∈ range n, ‖jump f i‖
def row (n : ℕ) := Icc 1 (n-1)
def power (n : ℕ) (f : ℕ → ℂ) : ℝ := ∑ i ∈ row n, ‖f i‖^2
def liftΛ (f : ℕ → ℂ) (i : ℕ) := f i * (Λ i : ℂ)
def wave (n : ℕ) (f : ℕ → ℂ) (α : ℝ) := expSum f (row n) α
def response (n : ℕ) (f : ℕ → ℂ) (α : ℝ) := wave n (liftΛ f) α
def joined (n : ℕ) (f : ℕ → ℂ) (α : ℝ) :=
  response n f α * response n (dual n f) α * e (-α*n)
def whole (n : ℕ) (f : ℕ → ℂ) := ∑ i ∈ row n, ‖f i‖^2 * coeff n i
def light (n M : ℕ) (f : ℕ → ℂ) := majorArcIntegral (joined n f) M ((n:ℝ)/M)
def shade (n M : ℕ) (f : ℕ → ℂ) := minorArcIntegral (joined n f) M ((n:ℝ)/M)

theorem band_dual (h : band n f) : band n (dual n f) := by
  intro i hi v
  have g := h (n-i) (by omega) (by simpa [dual] using v)
  omega

theorem dual_variation (n : ℕ) (f : ℕ → ℂ) : variation n (dual n f) = variation n f := by
  unfold variation
  rw [← sum_range_reflect (fun i => ‖jump f i‖) n]
  refine sum_congr rfl fun i hi => ?_
  have l := mem_range.mp hi
  rw [jump,jump,dual,dual,←map_sub,RCLike.norm_conj]
  rw [show n-1-i+1 = n-i by omega,show n-1-i = n-(i+1) by omega,norm_sub_rev]

theorem band_jump (h : band n f) (a : 8 ≤ n) (hi : i ∈ range n) (w : jump f i ≠ 0) :
    1 ≤ i ∧ n ≤ 4*i := by
  have := mem_range.mp hi
  by_cases b : f i = 0
  · have g := h (i+1) (by omega) (by simpa [jump,b] using w)
    omega
  · have g := h i (by omega) b
    omega

theorem vanishes (h : band n f) (a : 1≤n) : f n = 0 := by
  by_contra v
  have := h n le_rfl v
  omega

theorem variation_nn (n : ℕ) (f : ℕ → ℂ) : 0 ≤ variation n f :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem power_nn (n : ℕ) (f : ℕ → ℂ) : 0 ≤ power n f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_wave (n : ℕ) (f : ℕ → ℂ) : Continuous (wave n f) :=
  continuous_expSum _ _

theorem continuous_joined (n : ℕ) (f : ℕ → ℂ) : Continuous (joined n f) :=
  ((continuous_wave n _).mul (continuous_wave n _)).mul
    (continuous_e.comp (continuous_neg.mul continuous_const))

theorem periodic_joined (n : ℕ) (f : ℕ → ℂ) : Function.Periodic (joined n f) 1 := by
  have he : Function.Periodic (fun α : ℝ => e (-α*n)) 1 := by
    simpa only [Int.cast_neg,Int.cast_natCast,mul_neg,neg_mul] using e_periodic_mul_int (-(n:ℤ))
  exact ((periodic_expSum _ _).mul (periodic_expSum _ _)).mul he

theorem reconstruction (n : ℕ) (f : ℕ → ℂ) :
    representationIntegral (joined n f) = (whole n f : ℂ) := by
  unfold representationIntegral joined response wave
  rw [integral_expSum_mul_expSum_mul_e_neg]
  unfold whole
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun i hi => ?_
  have v := mem_Icc.mp hi
  have w : n-i ∈ row n := row_flip hi
  simp_rw [show ∀ j : ℕ, i+j=n ↔ j=n-i from fun j => by omega]
  rw [sum_ite_eq',ite_eq_left w]
  unfold liftΛ dual coeff
  rw [show n-(n-i) = i by omega]
  push_cast
  rw [show f i * (Λ i:ℂ) * (conj (f i) * (Λ (n-i):ℂ)) =
        f i * conj (f i) * (Λ i:ℂ) * (Λ (n-i):ℂ) by ring,Complex.mul_conj']
  ring

theorem separate (hM : 1 ≤ M) (g : 2*(M:ℝ)^2 ≤ n) (f : ℕ → ℂ) :
    (whole n f:ℂ) = light n M f + shade n M f := by
  obtain ⟨a,b⟩ := shape hM g
  rw [← reconstruction]
  exact representationIntegral_eq_majorArcIntegral_add_minorArcIntegral_of_continuous
    (periodic_joined n f) (continuous_joined n f) a b

#print axioms dual_variation
#print axioms reconstruction
#print axioms separate

end ZwsAudit.Mirror
end
