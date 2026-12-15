import ZwsCheckHingeMoment
import ZwsCheckHingeRestrict

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

theorem half_gap (hw : Upper n a b) (hp : p ∈ samples a b) :
    1/2 ≤ coordinate n (n-p) := by
  have h1 := hw.1.large
  have h2 := hw.2
  have h3 := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hl : 0 < Real.log n := by linarith only [hw.1.high]
  have hn : 16 ≤ (n:ℝ) := by exact_mod_cast h1
  have he : (n:ℝ) ≤ 4*((n-p:ℕ):ℝ) := by
    exact_mod_cast (by omega : n ≤ 4*(n-p))
  have hsq : (n:ℝ)^(1/2:ℝ) ≤ (n-p:ℕ) := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  rw [coordinate,le_div_iff₀ hl,← Real.log_rpow (by linarith : (0:ℝ)<n)]
  exact Real.log_le_log (by positivity) hsq

theorem mark_prime (hxy : band x y) (hl : 0 < Real.log n)
    (hm : m.Prime) (hr : 1/2 ≤ coordinate n m) :
    mark n (spline x y) m = (y-x)*(x+y) := by
  have hx := hxy.1
  have hy := hxy.2.2
  have hh := hxy.2.1
  rw [mark,hm.divisors,sum_pair hm.one_lt.ne,Zero.mob1,one_mul,
    spline_off hh.le (by linarith) (coordinate_nonneg hl hm.pos) (by linarith),
    mul_zero,add_zero,show coordinate n 1 = 0 by simp [coordinate],
    spline_linear hh.le (by linarith) le_rfl (by linarith)]
  ring

variable {S : Finset ℕ}

theorem prime_cost (hw : Upper n a b) (hxy : band x y)
    (hs : S ⊆ samples a b) (hp : ∀ p ∈ S, (n-p).Prime) :
    variation n S (spline x y) ≤ spanFactor x y * exactPairs n a b := by
  have hl : 0 < Real.log n := by linarith only [hw.1.high]
  have he := spanFactor_pos hxy
  rw [variation,exactPairs,Balance.response,mul_sum,mul_sum]
  have h0 (p : ℕ) (h : p ∈ samples a b) : 0 ≤ logWeight p :=
    Real.log_nonneg (by exact_mod_cast (inside hw.1 h).2.2.1)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · refine sum_le_sum (fun p h => ?_)
    have h' := hs h
    have hc := half_gap hw h'
    have ha := (le_div_iff₀ hl).mp hc
    have hx := hxy.1
    have hy := hxy.2.2
    have hh := hxy.2.1
    have h1 : 0 ≤ x+y := by linarith
    have h2 : x+y ≤ 1 := by linarith
    have hh' : 0 ≤ y-x := sub_nonneg.mpr hh.le
    have h3 := h0 p h'
    rw [mark_prime hxy hl (hp p h) hc,theta,ite_eq_left (hp p h),
      abs_of_nonneg (by positivity),spanFactor]
    have hm : Real.log n*(x+y) ≤ 2*Real.log (n-p:ℕ) := by
      linarith only [ha,mul_le_of_le_one_right hl.le h2]
    linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg h3 hh')]
  · intro p h _
    refine mul_nonneg he.le (mul_nonneg (h0 p h) ?_)
    unfold theta
    split
    · exact (gap_range hw.1 (mem_Ioc.mp (mem_filter.mp h).1).2).1
    · exact le_rfl

#print axioms prime_cost

end ZwsAudit.Hinge
end
