import ZwsCheckMomentMain

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open Finset Real PrimeSimplex ZwsAudit.Balance ZwsAudit.Sieve ZwsAudit.Hinge
open ZwsAudit.Slice
variable {K : ℝ × ℝ → ℝ} {u : Fin k → ℝ} {y : Fin (k+1) → ℕ} {η : ℝ} {d x : ℕ}

variable {A B : ℕ} {v w H K₁ : ℝ}

def alternating (n : ℕ) (S : Finset ℕ) (g : ℝ → ℝ) :=
  log n * ∑ p ∈ S, logWeight p * (mob (n-p) * mark n g (n-p))

def raw (n : ℕ) (g : ℝ → ℝ) := alternating n (samples (n/2) (5*n/8)) g

def signedRow (n : ℕ) := raw n (left AquilaSpline.Fit.panels)

lemma alt_var (S : Finset ℕ) (g : ℝ → ℝ) :
    |alternating n S g| ≤ Hinge.variation n S g := by
  rw [alternating,Hinge.variation,abs_mul,abs_of_nonneg (log_natCast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (log_natCast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [mul_left_comm,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Balance.mob_le _)

lemma alt_discard (hw : Upper n A B) (hxy : band v w)
    (h1 : Hinge.variation n ((samples A B).filter fun p => ¬clean n t (n-p)) (spline v w) ≤ H)
    (h2 : Hinge.variation n ((survivors n A B t).filter fun p => ¬Squarefree (n-p))
      (spline v w) ≤ K₁) :
    |alternating n (samples A B) (spline v w) -
      alternating n (rough n A B t) (spline v w)| ≤
      H + K₁ + spanFactor v w * exactPairs n A B := by
  let f := spline v w
  let R₁ := (samples A B).filter fun p => ¬clean n t (n-p)
  let R₂ := (survivors n A B t).filter fun p => ¬Squarefree (n-p)
  let R₃ := (simple n A B t).filter fun p => (n-p).Prime
  have h3 : Hinge.variation n R₃ f ≤ spanFactor v w * exactPairs n A B := by
    refine prime_cost hw hxy ?_ (fun p hp => (Finset.mem_filter.mp hp).2)
    exact fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  have ha := abs_le.mp ((alt_var R₁ f).trans h1)
  have hb := abs_le.mp ((alt_var R₂ f).trans h2)
  have hc := abs_le.mp ((alt_var R₃ f).trans h3)
  have he : alternating n (samples A B) f =
      alternating n (survivors n A B t) f + alternating n R₁ f := by
    unfold survivors R₁ alternating
    rw [← mul_add,sum_filter_add_sum_filter_not]
  have hj : alternating n (survivors n A B t) f =
      alternating n (simple n A B t) f + alternating n R₂ f := by
    unfold simple R₂ alternating
    rw [← mul_add,sum_filter_add_sum_filter_not]
  have hi : alternating n (simple n A B t) f =
      alternating n R₃ f + alternating n (rough n A B t) f := by
    unfold rough R₃ alternating
    rw [← mul_add,sum_filter_add_sum_filter_not]
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,he,hj,hi]

#print axioms alt_var
#print axioms alt_discard

end ZwsAudit.Moment
end
