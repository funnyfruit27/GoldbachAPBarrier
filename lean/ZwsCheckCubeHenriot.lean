import ZwsCheckCubeMajor

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def cost (n j : ℕ) :=
  log n * ∑ m ∈ Ico 2 n, Λ (n-m) * radProd (envelope n j) m

theorem radial :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      ∀ j : ℕ, cost n j ≤ C * sigma n * n * ampl j ^ 2 := by
  obtain ⟨D,hD,h⟩ := uniform_exp
  obtain ⟨J,R,hJ,hR,hh⟩ := shifted_prime_radProd_upper
  refine ⟨J*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop R] with n hn ev j
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h1 := mul_le_mul_of_nonneg_left
    (hh n hn ev (envelope n j) (env_nn n j) (env_max n j)) hl.le
  have h2 := mul_le_mul_of_nonneg_left (h n (by omega) j)
    (show 0 ≤ J * localFactor n * n by have := factor_nonneg n;positivity)
  refine h1.trans ?_
  change log n * (J*localFactor n*n/log n*exp (localExp n j)) ≤ _
  rw [← mul_assoc,mul_div_cancel₀ _ hl.ne']
  refine h2.trans ?_
  have h3 := mul_le_mul_of_nonneg_right (factor_le n) (show 0 ≤ J*D*n*ampl j^2 by positivity)
  linarith only [h3]

lemma root_level (j : ℕ) : sqrt (ampl j) = sqrt 2 ^ j := by
  unfold ampl
  induction j with
  | zero => simp
  | succ i ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]

lemma per_level (j : ℕ) (T : ℝ) :
    period j ^ 3 * sqrt (ampl j * T) * ampl j ^ 2 =
      (sqrt 2)⁻¹ ^ j * sqrt T := by
  have hp := ampl_pos j
  have he : (sqrt 2)⁻¹ ^ j = (sqrt (ampl j))⁻¹ := by
    rw [inv_pow,root_level]
  rw [he,Real.sqrt_mul hp.le,period]
  have hu := Real.sqrt_pos.mpr hp
  field_simp
  simp only [Real.sq_sqrt hp.le]

lemma level_sum (k : ℕ) :
    (∑ j ∈ range k, (sqrt 2)⁻¹ ^ j) ≤ 4 := by
  have h1 : 4/3 < sqrt 2 := (Real.lt_sqrt (by norm_num : (0:ℝ)≤4/3)).mpr (by norm_num)
  have h2 : (sqrt 2)⁻¹ < 3/4 := by
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    linarith
  have h3 : 0 < (sqrt 2)⁻¹ := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    rw [geom_sum_succ]
    linarith only [mul_le_mul_of_nonneg_left ih h3.le,h2]

#print axioms radial
#print axioms per_level
#print axioms level_sum

end ZwsAudit.Cube
end
