import ZwsCheckInterp
import ZwsCheckSize

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! Alternating, uniform bounds from the diagonal moment family. -/

theorem net_loss_bounds (n : 1024 ≤ N)
    (a₀ : 0 ≤ t) (a₁ : t ≤ 1/2) :
    0 ≤ tailLoss N r t ∧ tailLoss N r t ≤ radius r t * negativeMass N := by
  have e₁ := mul_nonneg (half_pos (triangular r)).le (pow_nonneg a₀ (r+1))
  have single : ∀ i ∈ middle N, 0 ≤ kernel r (excessDegree N i) *
      (pairKernel N i t * localLoss N i) ∧
      kernel r (excessDegree N i) * (pairKernel N i t * localLoss N i) ≤
        radius r t * localLoss N i := by
    intro i h
    have v := (mem_filter.mp h).1
    have u : 0 ≤ localLoss N i := le_max_right ..
    have l : 0 ≤ radius r t * localLoss N i := mul_nonneg e₁ u
    by_cases b₀ : excessDegree N i = 0
    · obtain ⟨p₀,q₀⟩ := (degree_zero n v).mp b₀
      have w : rawReflectedTerm N i = c*b := (true_pair n v p₀ q₀).1
      have w' : localLoss N i = 0 :=
        max_eq_right (neg_nonpos.mpr ((mul_nonneg c_pos.le b_pos.le).trans w.ge))
      simp [w']
    have a₂ : 1 ≤ excessDegree N i := by omega
    unfold pairKernel
    split
    · rw [←mul_assoc]
      exact ⟨mul_nonneg (mul_nonneg (kernel_nonneg a₂ r) (pow_nonneg a₀ _)) u,
        mul_le_mul_of_nonneg_right (sharp r a₂ a₀ a₁) u⟩
    · rw [zero_mul,mul_zero]
      exact ⟨le_rfl,l⟩
  unfold tailLoss negativeMass
  rw [mul_sum]
  exact ⟨sum_nonneg (fun i h => (single i h).1),sum_le_sum (fun i h => (single i h).2)⟩

theorem bracket :
    ∀ᶠ N : ℕ in evenInfinity, ∀ r : ℕ, 1 ≤ r → ∀ t : ℝ, 0<t → t ≤ 1/2 →
      0 ≤ (-1:ℝ)^r * (both N - evalAt r (corrAt N) t) ∧
      (-1:ℝ)^r * (both N - evalAt r (corrAt N) t) <
        radius r t * ((537/500)*H N) := by
  filter_upwards [eventually_even_ge 1024,absolute_ceiling] with N n h
  intro r j₀ t a₀ a₁
  have v := net_loss_bounds (r:=r) n a₀.le a₁
  rw [←samples n r a₀,residual n j₀,←mul_assoc,←mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]
  exact ⟨v.1,v.2.trans_lt (mul_lt_mul_of_pos_left h.2
    (mul_pos (half_pos _) (pow_pos a₀ _)))⟩

theorem original_of_even_samples
    (u : ∀ᶠ N : ℕ in atTop, Even N → LocalGRH N →
      ∃ (r : ℕ) (t : ℝ), 1 ≤ r ∧ Even r ∧ 0<t ∧ t≤1/2 ∧
        priceBudget N < 2 * evalAt r (corrAt N) t) : Original := by
  apply original_of_bidirectional_bound
  obtain ⟨d,w⟩ := eventually_even_iff.mp bracket
  filter_upwards [u,eventually_ge_atTop d] with N h n
  intro ev g
  obtain ⟨r,t,j₀,e₁,a₀,a₁,z⟩ := h ev g
  have v := (w N n ev r j₀ t a₀ a₁).1
  rw [e₁.neg_one_pow,one_mul] at v
  linarith only [z,v]

#print axioms bracket
#print axioms original_of_even_samples

end ZwsAudit.Nine
end
