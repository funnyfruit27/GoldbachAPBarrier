import ZwsCheckCapAffine

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

theorem raw_error (hw : Window n a b) (h : GoodRows n a b K)
    (hr : 1 ≤ r) (hp : primes P) (hs : survives P r) (hx : r*modulus P ≤ a)
    (w F : ℕ → ℝ) :
    |raw n a b r (affine P w F) - densityRow n a b r * affine P w F (localMass n)| ≤
      size P w F * K := by
  rw [raw_affine hp hs,model_affine hp hs,← sum_sub_distrib,expanded_size,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun U hU => ?_
  have hu := mem_powerset.mp hU
  have h1 : 1 ≤ r * modulus U := Nat.mul_pos hr (mod_pos (hp.mono hu))
  have h2 := (Nat.mul_le_mul_left r (modulus_mono hp hu)).trans hx
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h b hw.sorted le_rfl _ h1 h2) (abs_nonneg _)

def probe (n : ℕ) (S : Finset ℕ) (X : ℕ → ℝ) := ∏ p ∈ S, (localMass n p - X p)

def atomA (n : ℕ) (W S T : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ W then -1 else if p ∈ S ∩ T then 1-2*localMass n p else -1

def atomB (n : ℕ) (W S T : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ W then 1 else if p ∈ S ∩ T then localMass n p ^ 2 else localMass n p

theorem atom_size (ev : Even n) (hp : Nat.Prime p) :
    |atomA n W S T p| + |atomB n W S T p| ≤
      (if p ∈ W then 2 else 1) * (1 + localMass n p) := by
  obtain ⟨h1,h2,_⟩ := mass_bounds ev hp
  unfold atomA atomB
  split
  · rw [abs_neg,abs_one]
    linarith
  split
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * localMass n p),abs_of_nonneg (sq_nonneg _)]
    nlinarith
  rw [abs_neg,abs_one,abs_of_nonneg h1,one_mul]

theorem mass_budget (he : Price n) (hp : primes P) (hm : modulus P ≤ n) :
    (∏ p ∈ P, (1+localMass n p)) ≤ Real.log n ^ 2 := by
  have hm0 := mod_pos hp
  have ht := he (modulus P) hm0 hm
  have hx := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (modulus P))
  rw [mul_left_comm (modulus P:ℝ) (Real.log n ^ 2),
    mul_inv_cancel₀ (by exact_mod_cast hm0.ne'),mul_one] at hx
  refine le_trans ?_ hx
  rw [← div_eq_mul_inv,totient_formula,
    show (modulus P).primeFactors = P from Nat.primeFactors_prod hp,
    div_mul_eq_div_div,div_self (by exact_mod_cast hm0.ne'),one_div,Sieve.base,← prod_inv_distrib]
  refine prod_le_prod₀ (fun _ _ => add_nonneg zero_le_one (mass_nonneg _ _)) fun p h => ?_
  have hp' : (1:ℝ)<p := by exact_mod_cast (hp p h).one_lt
  have he' : (1-(p:ℝ)⁻¹)⁻¹ = 1+((p:ℝ)-1)⁻¹ := by
    have : 0 < (p:ℝ)-1 := by linarith
    field_simp
    ring
  rw [he',mass_prime _ (hp p h)]
  split <;> first | exact le_rfl | exact add_le_add_right (by positivity) _

#print axioms raw_error
#print axioms mass_budget

end ZwsAudit.Cap
end
