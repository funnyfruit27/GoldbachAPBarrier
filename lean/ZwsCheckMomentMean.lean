import ZwsCheckMomentTrack

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open Finset Real PrimeSimplex ZwsAudit.Balance ZwsAudit.Sieve ZwsAudit.Hinge
open ZwsAudit.Slice
variable {K : ℝ × ℝ → ℝ} {u : Fin k → ℝ} {y : Fin (k+1) → ℕ} {η : ℝ} {d x : ℕ}

/-- Central weighted mean in the indicated order of the two limits. -/
def HasMain (g : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
    ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n →
      |totalF n δ g - A*Zero.bench n| < ε*Zero.bench n

variable {A B : ℝ}
lemma add_total (n : ℕ) (δ : ℝ) (g f : ℝ → ℝ) :
    totalF n δ (fun t => g t + f t) = totalF n δ g + totalF n δ f := by
  simp only [totalF,Hinge.total,mark,mul_add,sum_add_distrib]

lemma mul_total (n : ℕ) (δ : ℝ) (c : ℝ) (g : ℝ → ℝ) :
    totalF n δ (fun t => c * g t) = c * totalF n δ g := by
  simp only [totalF,Hinge.total,mark,Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun d _ => ?_
  ring

lemma zero_mean : HasMain (fun _ => 0) 0 := by
  intro ε he
  refine ⟨1,one_pos,le_rfl,fun _ _ _ => ?_⟩
  filter_upwards [eventually_ge_atTop 72] with n hn ev _
  simpa [totalF,Hinge.total,mark] using mul_pos he (bench_pos hn ev)

lemma HasMain.add (hg : HasMain g A) (hf : HasMain f B) :
    HasMain (fun t => g t + f t) (A+B) := by
  intro ε he
  obtain ⟨a,ha,h1,hg'⟩ := hg (ε/2) (by positivity)
  obtain ⟨b,hb,_,hf'⟩ := hf (ε/2) (by positivity)
  refine ⟨min a b,lt_min ha hb,(min_le_left _ _).trans h1,fun δ hd hu => ?_⟩
  obtain ⟨h2,h3⟩ := le_min_iff.mp hu
  filter_upwards [hg' δ hd h2,hf' δ hd h3] with n h4 h5 ev hm
  rw [add_total,add_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_lt_add (h4 ev hm) (h5 ev hm)).trans_eq (by ring))

lemma HasMain.mul (hg : HasMain g A) (c : ℝ) : HasMain (fun t => c*g t) (c*A) := by
  intro ε he
  obtain ⟨a,ha,h1,hg'⟩ := hg (ε/(|c|+1)) (by positivity)
  refine ⟨a,ha,h1,fun δ hd hu => ?_⟩
  filter_upwards [hg' δ hd hu] with n h4 ev hm
  rw [mul_total,mul_assoc,← mul_sub,abs_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show |c| ≤ |c|+1 by linarith)
    (abs_nonneg _)) ?_
  have h2 := mul_lt_mul_of_pos_left (h4 ev hm) (show 0 < |c|+1 by positivity)
  rwa [← mul_assoc,mul_div_cancel₀ _ (by positivity : |c|+1 ≠ 0)] at h2

lemma mean_spline (g₀ : Global) {a b : ℝ} (hb : band a b) :
    HasMain (spline a b) (spanFactor a b) := by
  intro ε he
  have hp := spanFactor_pos hb
  obtain ⟨d,hd,h1,hr⟩ := forced_mass g₀ hb (div_pos he hp)
  refine ⟨d,hd,h1,fun δ ht hu => ?_⟩
  filter_upwards [hr δ ht hu] with n hn ev hm
  have hh := hn ev hm
  rw [hull,div_sub' hp.ne',abs_div,abs_of_pos hp,div_mul_eq_mul_div,
    div_lt_div_iff_of_pos_right hp] at hh
  exact hh

#print axioms zero_mean
#print axioms HasMain.add
#print axioms HasMain.mul
#print axioms mean_spline

end ZwsAudit.Moment
end
