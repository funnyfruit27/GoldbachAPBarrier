import ZwsCheckPositiveWitness

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def useSecond (n p : ℕ) : ℝ := if p = 3 ∨ p ∣ n then 0 else 1
def forbidden (n r s p : ℕ) := flag s p + useSecond n p * flag (n-r*s) p
def frequency (n p : ℕ) := (p:ℝ)⁻¹ + useSecond n p * (p:ℝ)⁻¹
def probes (n : ℕ) := Sieve.head (gauge n)

theorem forbidden_range (h : r*s ≤ n) (p : ℕ) :
    0 ≤ forbidden n r s p ∧ forbidden n r s p ≤ 1 := by
  unfold forbidden useSecond
  split
  · simpa using flag_bounds s p
  next hp =>
    have ht : ¬(p ∣ s ∧ p ∣ n-r*s) := by
      intro ⟨ha,hb⟩
      have he := dvd_add hb (dvd_mul_of_dvd_right ha r)
      rw [Nat.sub_add_cancel h] at he
      exact hp (Or.inr he)
    by_cases ha : p ∣ s
    · have hb : ¬ p ∣ n-r*s := fun e => ht ⟨ha,e⟩
      simp [flag,ha,hb]
    simpa [show flag s p = 0 from ite_eq_right ha] using flag_bounds (n-r*s) p

theorem frequency_ineq (ev : Even n) (hp : p.Prime) :
    0 ≤ frequency n p ∧ frequency n p ≤ 1/2 ∧ frequency n p ≤ 2/(p:ℝ) := by
  have he := hp.two_le
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast he
  have h0 : (0:ℝ) < p := by linarith
  rw [frequency,useSecond]
  split
  · rw [zero_mul,add_zero,← one_div]
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) h2,
      div_le_div_of_nonneg_right (by norm_num) h0.le⟩
  next h =>
    have ht : p ≠ 2 := by rintro rfl; exact h (Or.inr (even_iff_two_dvd.mp ev))
    have hu : p ≠ 3 := fun e => h (Or.inl e)
    have h4 : (4:ℝ) ≤ p := by exact_mod_cast (by omega : 4 ≤ p)
    rw [one_mul,← two_mul,← div_eq_mul_inv]
    exact ⟨by positivity,(div_le_div_iff₀ h0 (by norm_num)).mpr (by linarith),le_rfl⟩

theorem frequency_compare (hp : Nat.Prime p) (n : ℕ) :
    1 - frequency n p ≤
      (1 - (p:ℝ)⁻¹) * (1-localMass n p) * (if p = 3 then 2 else 1) := by
  rw [frequency,useSecond,mass_prime n hp]
  by_cases ht : p = 3
  · subst p
    split_ifs <;> norm_num
    contradiction
  by_cases hd : p ∣ n
  · simp [ht,hd]
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : (0:ℝ) < p := by linarith
  simp only [ht,hd,or_self,ite_false,one_mul,mul_one]
  apply le_of_eq
  field_simp
  ring

theorem freq_density (hn : 0 < n) (ev : Even n)
    {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    Sieve.density (frequency n) P ≤ 4 * (base P)^2 * sigma n := by
  unfold Sieve.density
  refine (prod_le_prod₀ (s:=P) (f:=fun p => 1 - frequency n p) (g:=fun p : ℕ =>
    (1 - (p:ℝ)⁻¹) * (1-localMass n p) * (if p = 3 then 2 else 1))
    (fun p ht => sub_nonneg.mpr ((frequency_ineq ev (hp p ht)).2.1.trans (by norm_num)))
    (fun p ht => frequency_compare (hp p ht) n)).trans ?_
  rw [prod_mul_distrib,prod_mul_distrib]
  have he : (∏ p ∈ P, if p = 3 then (2:ℝ) else 1) ≤ 2 := by
    rw [prod_ite_eq' P 3 (fun _ => (2:ℝ))]
    split <;> norm_num
  have hx : 0 ≤ Sieve.density (localMass n) P := prod_nonneg fun p ht =>
    sub_nonneg.mpr ((mass_bounds ev (hp p ht)).2.1.trans (by norm_num))
  have hb := base_nonnegative hp
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg hb hx)).trans ?_
  change base P * Sieve.density (localMass n) P * 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left (density_ceiling hn ev hp) hb]

#print axioms forbidden_range
#print axioms frequency_ineq
#print axioms freq_density

end ZwsAudit.Positive
end
