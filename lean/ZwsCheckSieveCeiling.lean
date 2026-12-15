import ZwsCheckSieveLocal

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {P : Finset ℕ}

theorem corr_full (n : ℕ) (P : Finset ℕ) : truncCorr n P ≤ sigma n := by
  have hs : 1 ≤ 2 * (∏' p : ℕ, twin p) := by
    rw [product_eq]
    linarith [primeProduct_lower]
  have hp : 0 ≤ ∏ p ∈ factors n, corr p := prod_nonneg fun _ hp =>
    zero_le_one.trans (corr_spec hp).2.2.2
  refine le_trans ?_ (le_mul_of_one_le_left hp hs)
  exact prod_le_prod_of_subset_of_one_le₀ inter_subset_right
    (fun _ h => zero_le_one.trans (corr_spec (mem_inter.mp h).2).2.2.2)
    (fun _ h _ => (corr_spec h).2.2.2)

theorem corr_point (hn : 0 < n) (hp : p.Prime) :
    1 - localMass n p ≤
      (1 - (p:ℝ)⁻¹) * (if p ∈ factors n then corr p else 1) * (if p = 2 then 2 else 1) := by
  rw [mass_prime n hp]
  by_cases he : p = 2
  · subst p
    simp only [factors, mem_filter,lt_self_iff_false,and_false,ite_false,ite_true]
    split <;> norm_num
  have h2 : 2 < p := by have := hp.two_le; omega
  have h3 : (2:ℝ)<p := by exact_mod_cast h2
  have h4 : 0 < (p:ℝ)-1 := by linarith
  have h5 : 0 < (p:ℝ)-2 := by linarith
  have h6 : 0 < (p:ℝ) := by linarith
  rw [ite_eq_right he, mul_one]
  by_cases hd : p ∣ n
  · have hf : p ∈ factors n := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩,h2⟩
    rw [ite_eq_left hd,ite_eq_left hf,corr]
    field_simp
    nlinarith
  have hf : p ∉ factors n := fun h => hd (corr_spec h).2.1
  rw [ite_eq_right hd,ite_eq_right hf,mul_one]
  exact sub_le_sub_left (inv_anti₀ h4 (by linarith : (p:ℝ)-1 ≤ p)) _

theorem density_ceiling (hn : 0 < n) (he : Even n) (hP : ∀ p ∈ P, Nat.Prime p) :
    density (localMass n) P ≤ 2 * base P * sigma n := by
  have ha : 0 ≤ truncCorr n P := prod_nonneg fun p hp =>
    zero_le_one.trans (corr_spec (mem_inter.mp hp).2).2.2.2
  have hb := base_nonnegative hP
  have hc : (∏ p ∈ P, if p = 2 then (2:ℝ) else 1) ≤ 2 := by
    rw [prod_ite_eq' P 2 (fun _ => (2:ℝ))]
    split <;> norm_num
  have hI : P ∩ factors n = P.filter (· ∈ factors n) := by ext; simp
  refine (prod_le_prod₀ (s:=P) (f:=fun p => 1 - localMass n p)
    (fun p hp => sub_nonneg.mpr ((mass_bounds he (hP p hp)).2.1.trans (by norm_num)))
    (fun p hp => corr_point hn (hP p hp))).trans ?_
  rw [prod_mul_distrib,prod_mul_distrib,← prod_filter,← hI]
  refine (mul_le_mul_of_nonneg_left hc (mul_nonneg hb ha)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (corr_full n P) hb]

#print axioms corr_full
#print axioms corr_point
#print axioms density_ceiling

end ZwsAudit.Sieve
end
