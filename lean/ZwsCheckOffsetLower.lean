import ZwsCheckOffsetDensity

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Offset
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def omitted (n : ℕ) := (factors n).filter (fun p => p ∉ teeth n)

lemma compare_factor (hc : (4:ℝ) ≤ cap n) (hp : p ∈ omitted n) :
    corr p ≤ exp (2*log p / cap n) := by
  have hpr := (corr_spec (mem_filter.mp hp).1).1
  have h : cap n < p := lt_of_not_ge fun hh =>
    (mem_filter.mp hp).2 (teeth_spec.mpr ⟨hh,hpr⟩)
  have h1 : 1 ≤ log p := by
    rw [Real.le_log_iff_exp_le (by linarith : (0:ℝ)<p)]
    linarith [Real.exp_one_lt_d9]
  have h2 : (0:ℝ) < p-2 := by linarith
  have h3 : (0:ℝ) < cap n := by linarith
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [show corr p = 1/(p-2:ℝ) + 1 by unfold corr;field_simp;ring]
  apply add_le_add_left
  rw [div_le_div_iff₀ h2 h3]
  linarith only [mul_le_mul_of_nonneg_right h1 h2.le,h,hc]

theorem omitted_small : ∀ᶠ n : ℕ in atTop, ∏ p ∈ omitted n, corr p ≤ 1+cost := by
  have hc : 0 < log (1+cost) := log_pos (by linarith only [cost_pos])
  filter_upwards [Hinge.slow (2/log (1+cost)) 1 exponent_pos,
    at_cap.eventually_ge_atTop 4,eventually_ge_atTop 1] with n h hc' hn
  have hp : 0 < cap n := by linarith
  have hu : omitted n ⊆ n.primeFactors := Subset.trans (filter_subset _ _) (filter_subset _ _)
  refine (prod_le_prod₀ (s:=omitted n)
    (fun p hm => zero_le_one.trans (corr_spec (mem_filter.mp hm).1).2.2.2)
    (fun p hm => compare_factor hc' hm)).trans ?_
  rw [← Real.exp_sum,← sum_div,← mul_sum,← Real.le_log_iff_exp_le (by linarith only [cost_pos] :
    0 < 1+cost),div_le_iff₀ hp]
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hc] at h
  change 2 * log n ≤ cap n * log (1+cost) at h
  linarith only [h,Sieve.log_dvd hn hu]

lemma lower_local (ev : Even n) (hp : p.Prime) :
    (1-(p:ℝ)⁻¹)*twin p*(if p ∈ factors n then corr p else 1)*(if p=2 then 2 else 1) ≤
      1-localMass n p := by
  by_cases he : p=2
  · subst p
    have ht := even_iff_two_dvd.mp ev
    norm_num [mass_prime n Nat.prime_two,twin,factors,ht]
  rw [ite_eq_right he,mul_one]
  exact factor_dom ev hp

lemma near_density (ev : Even n) (hz : 2 ≤ cap n) :
    base (teeth n) * (∏' p : ℕ, twin p) * truncCorr n (teeth n) * 2 ≤ massPrime n := by
  have ha : 0 ≤ truncCorr n (teeth n) := prod_nonneg fun p hp =>
    zero_le_one.trans (corr_spec (mem_inter.mp hp).2).2.2.2
  have hv := base_nonnegative (P:=teeth n) fun p h => (teeth_spec.mp h).2
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (twin_finite (teeth n)) hv) ha) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have h2 : 2 ∈ teeth n := teeth_spec.mpr ⟨by exact_mod_cast hz,Nat.prime_two⟩
  have h2' : (∏ p ∈ teeth n, if p=2 then (2:ℝ) else 1) = 2 := by
    rw [prod_ite_eq' (teeth n) 2 (fun _ => (2:ℝ)),ite_eq_left h2]
  have hi : teeth n ∩ factors n = (teeth n).filter (· ∈ factors n) := by ext;simp
  rw [← h2',truncCorr,hi,prod_filter,base,← prod_mul_distrib,← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_le_prod₀ (fun p h => ?_) (fun p h => lower_local ev (teeth_spec.mp h).2)
  have hv' : 0 ≤ 1-(p:ℝ)⁻¹ := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by exact_mod_cast (teeth_spec.mp h).2.one_lt.le))
  refine mul_nonneg (mul_nonneg (mul_nonneg hv' (twin_bounds p).1) ?_) ?_
  · split
    · rename_i h'
      exact zero_le_one.trans (corr_spec h').2.2.2
    · exact zero_le_one
  split <;> norm_num

theorem lower_density : ∀ᶠ n : ℕ in atTop, Even n →
    sigma n * massAll n ≤ (1+cost) * massPrime n := by
  filter_upwards [omitted_small,at_cap.eventually_ge_atTop 2]
    with n h hz ev
  have hh : (∏ p ∈ factors n, corr p) =
      truncCorr n (teeth n) * ∏ p ∈ omitted n, corr p := by
    have he : teeth n ∩ factors n = (factors n).filter (· ∈ teeth n) := by ext;simp [and_comm]
    rw [truncCorr,he]
    exact (prod_filter_mul_prod_filter_not _ _ _).symm
  have hc : 0 ≤ ∏ p ∈ omitted n, corr p := prod_nonneg fun _ hp =>
    zero_le_one.trans (corr_spec (mem_filter.mp hp).1).2.2.2
  have hp : 0 ≤ massPrime n := prod_nonneg fun _ h =>
    sub_nonneg.mpr ((mass_bounds ev (teeth_spec.mp h).2).2.1.trans (by norm_num))
  change 2*(∏' p : ℕ, twin p)*(∏ p ∈ factors n, corr p)*base (teeth n) ≤ _
  rw [hh]
  linarith only [mul_le_mul_of_nonneg_right (near_density ev hz) hc,
    mul_le_mul_of_nonneg_right h hp]

#print axioms omitted_small
#print axioms near_density
#print axioms lower_density

end ZwsAudit.Offset
end
