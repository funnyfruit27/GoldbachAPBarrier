import ZwsCheckHingeTruePrime
import ZwsCheckHingeSquareLoss

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def survivors (n a b : ℕ) (t : ℝ) := (samples a b).filter (fun p => clean n t (n-p))
def simple (n a b : ℕ) (t : ℝ) :=
  (survivors n a b t).filter (fun p => Squarefree (n-p))
def rough (n a b : ℕ) (t : ℝ) :=
  (simple n a b t).filter (fun p => ¬(n-p).Prime)

theorem rough_mem {t : ℝ} :
    p ∈ rough n a b t ↔ p ∈ samples a b ∧ clean n t (n-p) ∧
      Squarefree (n-p) ∧ ¬(n-p).Prime := by
  simp only [rough,simple,survivors,mem_filter,and_assoc]

def hull (n a b : ℕ) (t x y : ℝ) :=
  total n (rough n a b t) (spline x y) / spanFactor x y

theorem discard_bound (hw : Upper n a b) (hxy : band x y)
    (h1 : variation n ((samples a b).filter fun p => ¬clean n t (n-p)) (spline x y) ≤ H)
    (h2 : variation n ((survivors n a b t).filter fun p => ¬Squarefree (n-p))
      (spline x y) ≤ K) :
    |total n (rough n a b t) (spline x y) - score n a b (spline x y)| ≤
      H + K + spanFactor x y * exactPairs n a b := by
  have hl : 0 < Real.log n := by linarith only [hw.1.high]
  let f := spline x y
  let R₁ := (samples a b).filter fun p => ¬clean n t (n-p)
  let R₂ := (survivors n a b t).filter fun p => ¬Squarefree (n-p)
  let R₃ := (simple n a b t).filter fun p => (n-p).Prime
  have h3 : variation n R₃ f ≤ spanFactor x y * exactPairs n a b := by
    refine prime_cost hw hxy ?_ (fun p hp => (mem_filter.mp hp).2)
    exact fun _ hp => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have ha := abs_le.mp ((abs_total hl R₁ f).trans h1)
  have hb := abs_le.mp ((abs_total hl R₂ f).trans h2)
  have hc := abs_le.mp ((abs_total hl R₃ f).trans h3)
  have he : score n a b f = total n (survivors n a b t) f + total n R₁ f :=
    total_filter n (samples a b) f (fun p => clean n t (n-p))
  have hj : total n (survivors n a b t) f = total n (simple n a b t) f + total n R₂ f :=
    by unfold simple R₂ total; rw [← mul_add,sum_filter_add_sum_filter_not]
  have hi : total n (simple n a b t) f = total n R₃ f + total n (rough n a b t) f :=
    by unfold rough R₃ total; rw [← mul_add,sum_filter_add_sum_filter_not]
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,he,hj,hi]

theorem rough_profile (g : Global) (hxy : band x y) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ j : ℕ,
      ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Upper n a b →
      |hull n a b t x y - expected a b * sigma n| ≤
        C * (Real.sqrt t * sigma n * n + tol n j) + exactPairs n a b := by
  have hx : 0 ≤ x := (by norm_num : (0:ℝ) ≤ 1/100).trans hxy.1
  have hy : y ≤ 1 := hxy.2.2.trans (by norm_num)
  have hf := spanFactor_pos hxy
  obtain ⟨C,hC,ht⟩ := small_excision hx hxy.2.1.le hy
  refine ⟨(C+1)/spanFactor x y + 2,by positivity,fun t h1 h2 j => ?_⟩
  filter_upwards [weighted_profile g j,ht t 0 h1 h2,repeated_small h1 h2 j]
    with n hw hs hr he a b hu
  have he1 := hs he hu.1 _ (filter_subset (fun p => ¬clean n t (n-p)) (samples a b))
    (fun p hp => ⟨Nat.zero_le _,le_of_not_gt (mem_filter.mp hp).2⟩)
  rw [pow_zero,mul_one] at he1
  have he2 := hr hu.1 hxy _
    ((filter_subset (fun p => ¬Squarefree (n-p)) (survivors n a b t)).trans (filter_subset _ _))
    (fun p hp => ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
  have he3 := discard_bound hu hxy he1 he2
  have hs1 : 0 ≤ sigma n := le_trans zero_le_one (sigma_ge (by have := hu.1.large;omega) he)
  have hl : 0 ≤ Real.log n := by linarith only [hu.1.high]
  have h0 : 0 ≤ tol n j := by unfold tol; positivity
  rw [hull,div_sub' hf.ne',abs_div,abs_of_pos hf,div_le_iff₀ hf]
  refine (abs_sub_le _ (score n a b (spline x y)) _).trans ?_
  refine (add_le_add he3 (hw he hu.1 hxy)).trans ?_
  field_simp
  linarith only [show 0 ≤ Real.sqrt t * sigma n * n by positivity,
    show 0 ≤ spanFactor x y * Real.sqrt t * sigma n * n by positivity, mul_nonneg hC.le h0]

#print axioms rough_profile

end ZwsAudit.Hinge
end
