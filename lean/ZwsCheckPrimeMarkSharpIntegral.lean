import ZwsCheckPrimeMarkSharpStretch

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open scoped Topology ComplexConjugate
open PrimeMid hiding W
open PrimeWindow hiding factor budget
open SparseMid
open MeasureTheory
variable {X Y R n m p q a b u v j d k i r l A B V M : ℕ} {K T S F L D C ε η δ : ℝ}
  {U : Finset ℕ}



theorem stretched_integral (hk : 1 ≤ K) (hs : 1 ≤ S) (g : Good X (scale K X)) (p : Params (stretch K S) X) :
    1000000000 * Real.log X * S^2 * (∫ t in (0:ℝ)..1, W X (limit (stretch K S) X) t) ≤ X := by
  have u := p.log1
  have hy : 1 ≤ limit (stretch K S) X := by have := p.mid;have := p.two;omega
  have hx := p.big
  have xp : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have l : 0 < Real.log X := by linarith
  have w := W_integral g hy p.top
  have v : 1 + Real.log (limit (stretch K S) X) ≤ 2*Real.log X := by
    linarith only [u,Real.log_le_log (by positivity : (0:ℝ)<limit (stretch K S) X)
      (show (limit (stretch K S) X:ℝ) ≤ X by exact_mod_cast p.top)]
  apply (mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_left v (by positivity)))
      (by positivity : 0 ≤ 1000000000 * Real.log X * S^2)).trans
  rw [←mul_assoc,←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hfac := factor_ge (stretch K S)
  have m := pow_le_pow_left₀ (by positivity) p.floor 2
  rw [mul_pow,Real.sq_sqrt xp.le,mul_pow (factor (stretch K S)),←pow_mul,mul_pow] at m
  have b := mul_le_mul_of_nonneg_right (stretch_bottom hk hs)
    (show 0 ≤ (X:ℝ)^2 * Real.log X ^ 6 by positivity)
  rw [scale,mul_pow (K*Real.sqrt X),mul_pow K,Real.sq_sqrt xp.le]
  norm_num at m
  linarith only [b,mul_le_mul_of_nonneg_left m xp.le]

#print axioms stretched_integral

end ZwsAudit.PrimeMark
end
