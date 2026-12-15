import ZwsCheckFlipHalves
import ZwsCheckFlipIntegral
import ZwsCheckCapThree

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

open ZwsAudit.Hinge

def residual (n : ℕ) (t x y : ℝ) :=
  Hinge.total n (higher n (n/2) (5*n/8) t x) (spline x y) / spanFactor x y

def semis (n : ℕ) (t x y : ℝ) :=
  Hinge.total n (two n (n/2) (5*n/8) t x) (spline x y) / spanFactor x y

theorem split (n : ℕ) (t x y : ℝ) :
    signed n t x y = semis n t x y + residual n t x y := by
  unfold signed balancedMass semis residual two higher
  unfold Hinge.total
  rw [← add_div,← mul_add,sum_filter_add_sum_filter_not]

theorem two_charge (hw : Upper n (n/2) (5*n/8)) (hxy : band x y)
    (he : ε ≤ 1-2*y) (h4 : Real.log 4 ≤ ε * Real.log n) (t : ℝ) :
    semis n t x y ≤ ((x+y)/2)*segment n (x-ε) (1/2) := by
  let S := two n (n/2) (5*n/8) t x
  have h := fun p (hp : p ∈ S) => two_control hw hxy he h4 hp
  have hl : 0 < Real.log n := by linarith only [hw.1.high]
  have hx : 0 < x := by linarith only [hxy.1]
  have hy := hxy.2.1
  have hu : 0 < (y-x)*(x+y) := by have := sub_pos.mpr hy;have := hx.trans hy;positivity
  have hi : ∑ p ∈ S, logWeight p ≤
      ∑ r ∈ factorsAt n (x-ε) (1/2), Cap.row n (n/2) (5*n/8) r 0 := by
    rw [← sum_fiberwise_of_maps_to (t:=factorsAt n (x-ε) (1/2))
      (fun p hp => (h p hp).1) logWeight]
    apply sum_le_sum
    intro r _
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
      log_weight_nn hw.1 (mem_filter.mp hp).1)
    intro p hp
    rw [← (mem_filter.mp hp).2]
    exact (h p (mem_filter.mp hp).1).2.1
  have hj : ∑ p ∈ S, logWeight p * mark n (spline x y) (n-p) ≤
      (∑ r ∈ factorsAt n (x-ε) (1/2), Cap.row n (n/2) (5*n/8) r 0) * ((y-x)*(x+y)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hi hu.le)
    rw [sum_mul]
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h p hp).2.2 ?_
    exact log_weight_nn hw.1 (mem_filter.mp (h p hp).2.1).1
  rw [semis,Hinge.total,div_le_iff₀ (spanFactor_pos hxy),spanFactor,segment]
  exact (mul_le_mul_of_nonneg_left hj hl.le).trans_eq (by ring)

theorem bound_two (g : Global) (hxy : band x y) (he : 0 < ε) (hex : ε < x)
    (he' : ε ≤ 1-2*y) (hk : area (1/2) - area (x-ε) < K) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ t : ℝ, semis n t x y < ((x+y)/2*K)*bench n := by
  have hx : x-ε < 1/2 := by linarith only [hxy.2.1,hxy.2.2,he]
  have hp : 0 < (x+y)/2 := by linarith only [hxy.1,hxy.2.1]
  filter_upwards [whole_window,product_limit he,segment_half g (sub_pos.mpr hex) hx hk]
    with n hw h4 hu ev t
  rw [mul_assoc]
  exact (two_charge (hw ev) hxy he' h4 t).trans_lt (mul_lt_mul_of_pos_left (hu ev) hp)

#print axioms split
#print axioms two_charge
#print axioms bound_two

end ZwsAudit.Flip
end
