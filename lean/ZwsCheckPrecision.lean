import ZwsCheckDouble

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! Compare the actual loss with the total positive mass using the
published lower bound. No small-character theorem is used here. -/

theorem loss_sum (N : ℕ) :
    ∑ m ∈ center N, localLoss N m = total N - rawNet N := by
  unfold total rawNet
  rw [←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  change max (-rawReflectedTerm N i) 0 = max (rawReflectedTerm N i) 0 - rawReflectedTerm N i
  rcases le_total (rawReflectedTerm N i) 0 with e₁|e₁
  · rw [max_eq_left (neg_nonneg.mpr e₁),max_eq_right e₁,zero_sub]
  · rw [max_eq_right (neg_nonpos.mpr e₁),max_eq_left e₁,sub_self]

theorem negative_le_total (h : 0 < rawNet N) : negativeMass N < total N := by
  have q : negativeMass N ≤ ∑ m ∈ center N, localLoss N m :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_right ..)
  rw [loss_sum] at q
  exact q.trans_lt (sub_lt_self _ h)

theorem precision_bound (n : 1024 ≤ N) (h : 0 < rawNet N) {j : ℕ} (r₀ : j ≠ 0) :
    0 ≤ both N - filteredNet j N ∧ both N - filteredNet j N < total N / 64^j := by
  have a₀ := filter_bounds n r₀
  refine ⟨sub_nonneg.mpr a₀.1,a₀.2.trans_lt ?_⟩
  have v := mul_lt_mul_of_pos_left (negative_le_total h)
    (by positivity : (0:ℝ) < (1/64)^j)
  simpa only [div_eq_mul_inv,one_mul,inv_pow,mul_comm] using v

theorem explicit_filter :
    ∀ᶠ N : ℕ in evenInfinity, ∀ j : ℕ, j ≠ 0 → 64000*(k N:ℝ) ≤ 64^j →
      share N → priceBudget N < 2 * filteredNet j N := by
  filter_upwards [raw_floor,eventually_even_ge 1024] with N h n
  intro j hj size good
  have z := H_pos (show 1<N by omega)
  have p₀ := kp N
  have a₀ : 0 < rawNet N := (mul_pos (by norm_num [floorScore]) z).trans h
  have a₁ : 0 < total N := lt_of_le_of_lt (sum_nonneg (fun _ _ => le_max_right ..))
    (negative_le_total a₀)
  have a₂ := (precision_bound n a₀ hj).2.trans_le
    (div_le_div_of_nonneg_left a₁.le (by positivity) size)
  have b₂ : rawNet N ≤ total N := by
    unfold rawNet total
    exact sum_le_sum fun i _ => le_max_left _ _
  unfold share at good
  rw [div_le_iff₀ (by positivity)] at good
  rw [lt_div_iff₀ (by positivity)] at a₂
  rw [priceBudget,div_lt_iff₀ (by positivity)]
  unfold floorScore at h
  linarith only [a₂,good,h,b₂,z]

theorem exists_filter_iff (n : 1024 ≤ N) :
    (∃ j : ℕ, j ≠ 0 ∧ priceBudget N < 2 * filteredNet j N) ↔
      priceBudget N < 2*both N := by
  constructor
  · rintro ⟨j,t₁,h⟩
    exact h.trans_le (mul_le_mul_of_nonneg_left (filter_bounds n t₁).1 (by norm_num))
  intro h
  have l : Tendsto (fun j : ℕ => ((1:ℝ)/64)^j * negativeMass N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num)).mul_const (negativeMass N)
  have v : 0 < both N - priceBudget N/2 := by linarith only [h]
  obtain ⟨j,r₀,u⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (l.eventually (eventually_lt_nhds v))).exists
  refine ⟨j,r₀.ne',?_⟩
  have w := (filter_bounds n r₀.ne').2.trans_lt u
  linarith only [w]

#print axioms negative_le_total
#print axioms precision_bound
#print axioms explicit_filter
#print axioms exists_filter_iff

end ZwsAudit
end
