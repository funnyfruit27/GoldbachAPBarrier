import ZwsCheckMass

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! Relate the count of oriented pairs to the exact weighted central mass.
An optional non-coprime prime midpoint is not required for the lower bound. -/

theorem included (n : 1 < N) : hits N ⊆ central N := by
  intro i hi
  obtain ⟨u,t,_⟩ := mem_filter.mp hi
  obtain ⟨h,a₁,b₁⟩ := mem_filter.mp u
  have n₁ : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt n)
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨t.pos,(mem_center.mp h).1⟩,?_,?_⟩
  · apply (le_div_iff₀ n₁).mpr
    have : 3*(N:ℝ) ≤ 8*i := by exact_mod_cast a₁
    linarith
  · apply (div_le_iff₀ n₁).mpr
    have : 8*(i:ℝ) ≤ 5*N := by exact_mod_cast b₁
    linarith

theorem inner_log (g : 10 ≤ Real.log N) (p₁ : p.Prime) (e₁ : 3*N≤8*p) :
    9/10 * Real.log N ≤ Real.log p := by
  have l : 0 < (N:ℝ) := by
    by_contra! h
    have : (N:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this,Real.log_zero] at g
    norm_num at g
  have p₀ : 0 < (p:ℝ) := by exact_mod_cast p₁.pos
  have v : (N:ℝ) ≤ 8/3*p := by
    have : 3*(N:ℝ) ≤ 8*p := by exact_mod_cast e₁
    linarith
  have z := Real.log_le_log l v
  rw [Real.log_mul (by norm_num) p₀.ne'] at z
  have t : Real.log (8/3) < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<8/3)).mpr
      ((by norm_num : (8:ℝ)/3 < 2.7182818283).trans Real.exp_one_gt_d9)
  linarith

theorem central_from_count (n : 1 < N) (g : 10 ≤ Real.log N) :
    81/100 * Real.log N ^ 2 * (hits N).card / N ≤ centralMass N := by
  unfold centralMass
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [mul_comm _ ((hits N).card:ℝ),←nsmul_eq_mul,←sum_const]
  refine le_trans (b:=(∑ m ∈ hits N, theta m * theta (N-m))) ?_ ?_
  · refine sum_le_sum fun i h => ?_
    obtain ⟨hm,u,v⟩ := mem_filter.mp h
    obtain ⟨_,p₁,q₁⟩ := mem_filter.mp hm
    rw [theta,theta,ite_eq_left u,ite_eq_left v]
    have a₁ := inner_log g u p₁
    have a₂ := inner_log g v (by omega)
    have l : 0 ≤ 9/10 * Real.log N := by linarith
    convert mul_le_mul a₁ a₂ l (Real.log_natCast_nonneg i) using 1
    ring
  · refine sum_le_sum_of_subset_of_nonneg (included n) ?_
    intro i _ _
    have t₀ : ∀ p, 0 ≤ theta p := fun p => by
      unfold theta
      split
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
    exact mul_nonneg (t₀ _) (t₀ _)

#print axioms central_from_count

end ZwsAudit
end
