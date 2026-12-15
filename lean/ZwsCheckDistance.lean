import ZwsCheckBand

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! This distance controls the coefficients. It asserts no lower bound for a signed prime discrepancy. -/
open SpectralChen.Sampling

def distance (N : ℕ) (f : ℕ → ℝ) :=
  ∑ p ∈ band N, |weight N p - f p| / (p:ℝ)

theorem band_distance (hn : 1 < N) {f : ℕ → ℝ} (g : Gap N f) :
    (3/8:ℝ) * ((∑ p ∈ band N, bias p) / Real.log N) ≤ distance N f := by
  unfold distance
  rw [Finset.sum_div,mul_sum]
  refine Finset.sum_le_sum fun p h => ?_
  have hl := (length_band hn h).2
  obtain ⟨k,hu⟩ := band_coeff hn h
  have zero := g p (chosen h).1 (chosen h).2.2.1
  have sign : weight N p ≤ 0 := by linarith
  rw [zero,sub_zero,abs_of_nonpos sign]
  have eq : bias p / Real.log N = len N p / p := by
    unfold bias len
    ring
  rw [eq, ←mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
  rw [k]
  norm_num [rightEnd,b,gap] at hl ⊢
  linarith

theorem whole_band :
    ∀ᶠ N : ℕ in atTop, ∀ f, Gap N f → 1/40 < distance N f := by
  have z := band_limit.const_mul (3/8:ℝ)
  filter_upwards [eventually_gt_atTop 1,z.eventually
    (Ioi_mem_nhds (show (1:ℝ)/40 < 3/8 * (2/25) by norm_num))] with N hn h
  exact fun f w => lt_of_lt_of_le h (band_distance hn w)

theorem no_approximation :
    ∀ᶠ N : ℕ in atTop, ∀ (ι : Type) (s : Finset ι) (D a : ι → ℝ) (f : ι → ℕ → ℝ),
      (∀ i ∈ s, 1 ≤ D i ∧ D i ≤ (N:ℝ)^(5/8:ℝ) ∧ Triple (D i) (f i)) →
      1/40 < distance N (fun p => ∑ i ∈ s, a i * f i p) := by
  filter_upwards [whole_band,eventually_gt_atTop 1] with N h n
  intro ι s D a₀ f h₁
  apply h _ (linear_gap f a₀ s (fun i hi => ?_))
  exact vanish n (h₁ i hi).2.2 (h₁ i hi).1 (h₁ i hi).2.1

#print axioms whole_band
#print axioms no_approximation

end ZwsAudit
end
