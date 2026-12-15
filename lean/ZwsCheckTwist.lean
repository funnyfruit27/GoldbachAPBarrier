import ZwsCheckDickman
import Mathlib.NumberTheory.DirichletCharacter.Basic

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! A consequence of the precise small-modulus input when supplied.
No assertion about the additional correlated factor gain N m is assumed. -/

def smallEstimate (F : ℕ → ℝ) (C D : ℝ) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 3 ≤ Y → ∀ q : ℕ, ∀ [NeZero q],
    (q:ℝ) ≤ (Real.log Y)^C → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, (F n:ℂ) * χ (n : ZMod q)‖ ≤ K*Y*(Real.log Y)^(-D)

theorem extract {C D : ℝ} (ha : smallEstimate (dye (1/2)) C D)
    (hb : smallEstimate (dye 1) C D) : smallEstimate testWeight C D := by
  obtain ⟨K₁,z₁,x₁⟩ := ha
  obtain ⟨K₂,z₂,x₂⟩ := hb
  refine ⟨4*K₁+K₂,by positivity,?_⟩
  intro Y u q inst o χ k₁
  let S := fun t : ℝ =>
    ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, (dye t n:ℂ) * χ (n:ZMod q)
  have z :
      (∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, (testWeight n:ℂ) * χ (n:ZMod q)) =
      4*S (1/2) - S 1 := by
    unfold S
    rw [mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold testWeight
    push_cast
    ring
  rw [z]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul, show ‖(4:ℂ)‖ = (4:ℝ) by norm_num]
  have l : ‖S (1/2)‖ ≤ K₁*Y*(Real.log Y)^(-D) := x₁ _ u q o χ k₁
  have g : ‖S 1‖ ≤ K₂*Y*(Real.log Y)^(-D) := x₂ _ u q o χ k₁
  linarith only [l,g]

#print axioms extract

end ZwsAudit
end
