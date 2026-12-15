import ZwsCheckMomentTrim

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open Finset Real PrimeSimplex ZwsAudit.Balance ZwsAudit.Sieve ZwsAudit.Hinge
open ZwsAudit.Slice
variable {K : ℝ × ℝ → ℝ} {u : Fin k → ℝ} {y : Fin (k+1) → ℕ} {η : ℝ} {d x : ℕ}

/-- At a central miss the restrictions on the reflected integer can all be
removed from the alternating sum, including the exclusion of primes. -/
def HasTail (g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      |raw n g - moebiusF n δ g| < ε*Zero.bench n

theorem alt_spline {v w : ℝ} (h : band v w) : HasTail (spline v w) := by
  intro ε he
  have hx : 0 ≤ v := (by norm_num : (0:ℝ) ≤ 1/100).trans h.1
  have hy : w ≤ 1 := h.2.2.trans (by norm_num)
  obtain ⟨C,hC,ht⟩ := small_excision hx h.2.1.le hy
  obtain ⟨d,hd,h1,h2⟩ := shrink (show 0 < C+1 by positivity) he
  refine ⟨d,hd,h1,fun t ha hb => ?_⟩
  have hc := hb.trans h1
  filter_upwards [whole_window,ht t 0 ha hc,repeated_small ha hc 1,h2 t ha hb] with
    n hw hs hr h3 ev hm
  have hu := hw ev
  let A := n/2
  let B := 5*n/8
  have he1 := hs ev hu.1 _ (Finset.filter_subset (fun p => ¬clean n t (n-p)) (samples A B))
    (fun p hp => ⟨Nat.zero_le _,le_of_not_gt (Finset.mem_filter.mp hp).2⟩)
  rw [pow_zero,mul_one] at he1
  have he2 := hr hu.1 h _
    ((Finset.filter_subset (fun p => ¬Squarefree (n-p)) (survivors n A B t)).trans
      (Finset.filter_subset _ _))
    (fun p hp => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2,(Finset.mem_filter.mp hp).2⟩)
  refine (alt_discard hu h he1 he2).trans_lt (lt_of_le_of_lt ?_ (h3 ev hm))
  have h0 : 0 ≤ sigma n := le_trans zero_le_one (Zero.sigma_ge (by have := hu.1.large;omega) ev)
  have h4 : 0 ≤ exactPairs n (n/2) (5*n/8) := by
    unfold exactPairs Balance.response
    refine sum_nonneg fun p _ => mul_nonneg (log_natCast_nonneg _) ?_
    unfold theta
    split
    · exact log_natCast_nonneg _
    · exact le_rfl
  have h5 : spanFactor v w ≤ 1 := by
    unfold spanFactor
    linarith only [h.1,h.2.2]
  have h6 : 0 ≤ tol n 1 := by unfold tol; positivity
  linarith only [mul_nonneg hC.le h6,show 0 ≤ Real.sqrt t*sigma n*n by positivity,
    mul_le_of_le_one_left h4 h5]

#print axioms alt_spline

end ZwsAudit.Moment
end
