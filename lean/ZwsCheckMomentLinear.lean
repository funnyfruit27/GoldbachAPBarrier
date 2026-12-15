import ZwsCheckMomentAlmost

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open Finset Real PrimeSimplex ZwsAudit.Balance ZwsAudit.Sieve ZwsAudit.Hinge
open ZwsAudit.Slice
variable {K : ℝ × ℝ → ℝ} {u : Fin k → ℝ} {y : Fin (k+1) → ℕ} {η : ℝ} {d x : ℕ}

lemma add_alt (n : ℕ) (S : Finset ℕ) (f g : ℝ → ℝ) :
    alternating n S (fun t => f t + g t) = alternating n S f + alternating n S g := by
  simp only [alternating,mark,mul_add,sum_add_distrib]

lemma mul_alt (n : ℕ) (S : Finset ℕ) (c : ℝ) (g : ℝ → ℝ) :
    alternating n S (fun t => c * g t) = c * alternating n S g := by
  unfold alternating mark
  rw [mul_left_comm c]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_left_comm c,mul_left_comm c (mob _)]
  simp only [Finset.mul_sum,mul_left_comm c]

lemma zero_tail : HasTail (fun _ => 0) := by
  intro ε he
  refine ⟨1,one_pos,le_rfl,fun _ _ _ => ?_⟩
  filter_upwards [eventually_ge_atTop 72] with n hn ev _
  simpa [raw,alternating,moebiusF,mark] using mul_pos he (bench_pos hn ev)

lemma HasTail.add (hg : HasTail g) (hf : HasTail f) :
    HasTail (fun t => g t + f t) := by
  intro ε he
  obtain ⟨a,ha,h1,hg'⟩ := hg (ε/2) (by positivity)
  obtain ⟨b,hb,_,hf'⟩ := hf (ε/2) (by positivity)
  refine ⟨min a b,lt_min ha hb,(min_le_left _ _).trans h1,fun δ hd hu => ?_⟩
  obtain ⟨h2,h3⟩ := le_min_iff.mp hu
  filter_upwards [hg' δ hd h2,hf' δ hd h3] with n h4 h5 ev hm
  change |alternating n (samples (n/2) (5*n/8)) _ - alternating n (track n δ) _| < _
  rw [add_alt,add_alt,add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_lt_add (h4 ev hm) (h5 ev hm)).trans_eq (by ring))

lemma HasTail.mul (hg : HasTail g) (c : ℝ) : HasTail (fun t => c*g t) := by
  intro ε he
  obtain ⟨a,ha,h1,hg'⟩ := hg (ε/(|c|+1)) (by positivity)
  refine ⟨a,ha,h1,fun δ hd hu => ?_⟩
  filter_upwards [hg' δ hd hu] with n h4 ev hm
  change |alternating n (samples (n/2) (5*n/8)) _ - alternating n (track n δ) _| < _
  rw [mul_alt,mul_alt,← mul_sub,abs_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show |c| ≤ |c|+1 by linarith)
    (abs_nonneg _)) ?_
  have h2 := mul_lt_mul_of_pos_left (h4 ev hm) (show 0 < |c|+1 by positivity)
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : |c|+1 ≠ 0)] at h2
  exact h2

#print axioms zero_tail
#print axioms HasTail.add
#print axioms HasTail.mul

end ZwsAudit.Moment
end
