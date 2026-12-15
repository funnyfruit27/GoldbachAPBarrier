import ZwsCheckPrimeMarkLossScale
import Midpoint.Count

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open scoped Topology ComplexConjugate
open PrimeMid hiding W
open PrimeWindow SparseMid
open MeasureTheory
variable {X Y R n m p q a b u v j d k i r l A B V M : ℕ} {K T S F L D C ε η δ : ℝ}
  {U : Finset ℕ}



theorem scaled_dual {f g s : ℕ → ℝ} {A z : ℝ} {Y L : ℝ} (hx : 0<Y) (hl : 0<L)
    (hz : ∀ t : ℝ, ‖poly (6*X) s t‖ ≤ z)
    (hs : (∑ i ∈ range (6*X+1), s i ^ 2) = z)
    (hf : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖ft X g t‖ ≤ A + Real.sqrt (W X V t)) :
    2*∑ i ∈ range (6*X+1), conv X f g i*s i ≤
      (4096*A^2/Y + z/(65536*L))*(∑ i ∈ range (3*X+1), f i^2) +
      Y/4096*z + (65536*z*L)*(∫ t in (0:ℝ)..1, W X V t) := by
  apply (dual _ _ _).trans
  let a := 4096*A^2/Y + z/(65536*L)
  let b := Y/4096
  let c := 65536*z*L
  have i : Continuous (fun t => a*‖poly (3*X) f t‖^2) :=
    continuous_const.mul ((poly_cont _ _).norm.pow 2)
  have j : Continuous (fun t => b*‖poly (6*X) s t‖^2) :=
    continuous_const.mul ((poly_cont _ _).norm.pow 2)
  have k : Continuous (fun t => c*W X V t) := continuous_const.mul (W_cont _ _)
  apply le_trans (b:= ∫ t in (0:ℝ)..1, a*‖poly (3*X) f t‖^2+b*‖poly (6*X) s t‖^2+c*W X V t)
  · refine intervalIntegral.integral_mono_on zero_le_one
      (((continuous_const.mul (poly_cont _ _).norm).mul (poly_cont _ _).norm).intervalIntegrable _ _)
      (((i.add j).add k).intervalIntegrable _ _) ?_
    intro t ht
    rw [poly_conv,norm_mul]
    exact SparseMid.split_cost hx hl (norm_nonneg _) (norm_nonneg _) (hz t) (W_nn _ _ _) (hf t ht)
  · have ij : Continuous (fun t => a*‖poly (3*X) f t‖^2+b*‖poly (6*X) s t‖^2) := i.add j
    rw [intervalIntegral.integral_add (ij.intervalIntegrable _ _) (k.intervalIntegrable _ _),
        intervalIntegral.integral_add (i.intervalIntegrable _ _) (j.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,parseval,parseval,hs]

#print axioms scaled_dual

end ZwsAudit.PrimeMark
end
