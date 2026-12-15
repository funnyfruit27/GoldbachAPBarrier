import ZwsCheckCapLoss
import ZwsCheckCapMertens
import ZwsCheckCapTriples

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

def slopePrice (t x ε y : ℝ) := (1+ε)^3 * (x-t+ε) / y + ε

theorem sum_main (hw : Window n (n/2) (5*n/8)) (ev : Even n)
    (hy : 0 < y) (he : 0 < ε)
    (hh : ∑ r ∈ factorsAt n t x, Real.log r / (r:ℝ) ≤ (x-t+ε)*Real.log n) :
    (∑ r ∈ factorsAt n t x, Real.log r * (budget n (n/2) (5*n/8) ε y / r)) ≤
      ((1+ε)^3 * (x-t+ε) / y) * bench n := by
  have hl : 0 < Real.log n := by linarith only [hw.high]
  have h0 : 0 ≤ budget n (n/2) (5*n/8) ε y := by
    have h1 := (expected_range hw).1
    have h2 := zero_le_one.trans (sigma_ge (by have := hw.large;omega) ev)
    unfold budget
    positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh h0).trans ?_)
  · rw [mul_sum]
    exact sum_le_sum fun _ _ => le_of_eq (by ring)
  unfold budget bench
  exact le_of_eq (by field_simp)

theorem joint_upper (g : Global) (ht : 0 < t) (hx : t ≤ x) (hv : Hinge.band x H)
    (hy : 0 < y) (hr : x+2*y < 1/2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      Hinge.prime3 n (n/2) (5*n/8) t x ≤ slopePrice t x ε y * bench n := by
  obtain ⟨U,K,hK,h⟩ := all_rows g ht hy (show x+2*y < 1 by linarith) he
  have hx' : x ≤ 1 := by linarith
  filter_upwards [whole_window,h,mertens_multipliers ht hx he,
    charge_small U hK.le hx' hr he t] with n hw hn hm hc ev
  have hw' := (hw ev).1
  refine (triple_upper hw' hv (show y < 1-x by linarith) t).trans ?_
  have hu := fun (r : ℕ) (ha : r ∈ factorsAt n t x) =>
    mul_le_mul_of_nonneg_left (hn ev hw' r ha)
      (Real.log_nonneg (by exact_mod_cast (in_factors.mp ha).1.pos : 1 ≤ (r:ℝ)))
  refine (sum_le_sum hu).trans ?_
  simp only [mul_add,sum_add_distrib]
  rw [slopePrice,add_mul]
  exact add_le_add (sum_main hw' ev hy he hm) (hc ev)

#print axioms joint_upper

end ZwsAudit.Cap
end
