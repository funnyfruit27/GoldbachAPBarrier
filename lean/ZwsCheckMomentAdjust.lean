import ZwsCheckMomentComplement
import ZwsCheckMomentCover

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open Finset Real PrimeSimplex ZwsAudit.Balance ZwsAudit.Sieve ZwsAudit.Hinge
open ZwsAudit.Slice
variable {K : ℝ × ℝ → ℝ} {u : Fin k → ℝ} {y : Fin (k+1) → ℕ} {η : ℝ} {d x : ℕ}

/- The second argument is measured in log m. The first one restores the
   original log N normalization, without replacing log m by log N. -/
def adjusted (g : ℝ → ℝ) (z : ℝ × ℝ) :=
  z.1/2-z.1*z.2-g (z.1*z.2)+g (z.1-z.1*z.2)

lemma adj_cont (hg : Continuous g) : Continuous (adjusted g) := by
  unfold adjusted
  fun_prop

lemma adj_end (h1 : ∀ t ∈ Set.Icc (0:ℝ) 1, 1/2-t = g t-g (1-t)+f t) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, adjusted g (1,t) = f t := by
  intro t ht
  simp only [adjusted,one_mul]
  linarith only [h1 t ht]

theorem adj_exact (hm : 1 < m) (hs : Squarefree m) (hc : ¬m.Prime) (n : ℕ) (g : ℝ → ℝ) :
    mark m (fun t => adjusted g (coordinate n m,t)) m =
      mob m * mark n g m - mark n g m := by
  have h1 : (∑ d ∈ m.divisors, mob d * coordinate n d) = 0 := by
    simp only [coordinate,← mul_div_assoc,← Finset.sum_div,mu_log hs hc,zero_div]
  have h2 : (∑ d ∈ m.divisors, mob d * (coordinate n m/2)) = 0 := by
    rw [← sum_mul,mu_cancel hm,zero_mul]
  conv_lhs =>
    rw [mark]
    simp only [adjusted,coord_prod hm,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,h1,h2,
      flipped_sum hs n g]
  unfold mark
  ring

lemma pay_gap (hm : 1 < m) (hs : Squarefree m) (hc : ¬m.Prime) (n : ℕ) (g : ℝ → ℝ) :
    mark n g m - mob m * mark n g m ≤ bill n (adjusted g) m := by
  rw [bill,adj_exact hm hs hc]
  rw [neg_sub]
  exact le_max_right _ _

#print axioms adj_exact
#print axioms pay_gap

end ZwsAudit.Moment
end
