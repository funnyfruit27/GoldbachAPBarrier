import ZwsCheckDivisorAnti
import ZwsCheckDivisorRow

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Divisor
open AquilaSpline AquilaSpline.Fit AquilaSpline.SourceSpline
open Real ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Hinge ZwsAudit.Moment
open Finset
variable {k m n i j : ℕ} {δ α β ε c C t R a b x y u v : ℝ} {p h f q g : ℝ → ℝ}

variable {b₁ w : ℕ → ℝ}

/-- One-sided partial summation with the end term retained. -/
theorem partial_bound (hw : Antitone w)
    (hb : ∀ k ≤ m, (∑ i ∈ Finset.range k, b₁ i) ≤ C) :
    (∑ i ∈ Finset.range m, b₁ i * w i) ≤
      C * w 0 - (C - ∑ i ∈ Finset.range m, b₁ i) * w m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun i hi => hb i (Nat.le_succ_of_le hi))
    have h2 := mul_nonneg (sub_nonneg.mpr (hb (k+1) le_rfl))
      (sub_nonneg.mpr (hw (Nat.le_succ k)))
    rw [Finset.sum_range_succ] at h2
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linarith only [h1,h2]

theorem finite_abel (hw : Antitone w) (hn : 0 ≤ w m)
    (hb : ∀ k ≤ m, (∑ i ∈ Finset.range k, b₁ i) ≤ C) :
    (∑ i ∈ Finset.range m, b₁ i * w i) ≤ C * w 0 :=
  (partial_bound hw hb).trans
    (sub_le_self _ (mul_nonneg (sub_nonneg.mpr (hb _ le_rfl)) hn))

theorem shift_sum (b₁ : ℕ → ℝ) (m : ℕ) :
    (∑ d ∈ Finset.Icc 1 m, b₁ d) = ∑ i ∈ Finset.range m, b₁ (i+1) := by
  have he : Finset.Icc 1 m = (Finset.range m).image (fun i => i+1) := by
    ext d
    rw [Finset.mem_Icc,Finset.mem_image]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨d-1,Finset.mem_range.mpr (by omega),by omega⟩
    rintro ⟨i,h,rfl⟩
    have := Finset.mem_range.mp h
    exact ⟨by omega,by omega⟩
  rw [he,Finset.sum_image (by intro i _ j _ h;exact Nat.succ.inj h)]

#print axioms partial_bound
#print axioms finite_abel
#print axioms shift_sum

end ZwsAudit.Divisor
end
