import ZwsCheckAverage

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! The normalization of the all-even average is explicit. -/
variable {X : ℕ}

theorem interval_mean (X : ℕ) :
    ∑ i ∈ Finset.Ioc (3*X) (5*X), singularSeries (2*i) ≤ 7*(X:ℝ) := by
  have sub : Finset.Icc 1 (3*X) ⊆ Finset.Icc 1 (5*X) := by
    intro i h
    have h₀ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨h₀.1,by omega⟩
  have w : Finset.Icc 1 (5*X) \ Finset.Icc 1 (3*X) = Finset.Ioc (3*X) (5*X) := by
    ext i
    constructor
    · intro z
      obtain ⟨t,w⟩ := Finset.mem_sdiff.mp z
      have u := mem_Icc.mp t
      have v : ¬ (1 ≤ i ∧ i ≤ 3*X) := fun h => w (mem_Icc.mpr h)
      exact mem_Ioc.mpr ⟨by omega,u.2⟩
    · intro z
      have u := mem_Ioc.mp z
      exact Finset.mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,u.2⟩,
        fun w => u.1.not_ge (mem_Icc.mp w).2⟩
  have t : ∑ i ∈ Finset.Icc 1 (3*X), (1:ℝ) ≤ ∑ i ∈ Finset.Icc 1 (3*X), singularSeries (2*i) :=
    sum_le_sum (fun i _ => singularSeries_lower _)
  rw [←w,sum_sdiff_eq_sub sub]
  have b₁ := mean_two (5*X)
  simp [Nat.card_Icc] at t
  push_cast at b₁
  linarith only [t,b₁]

#print axioms interval_mean

end ZwsAudit
end
