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



lemma extended_model (p : Params (stretch K S) X) (hs : 1 ≤ S) :
    7*(limit (stretch K S) X:ℝ)*level X*Real.log X ≤
      7*(S*factor K)*(X:ℝ)^(3/4:ℝ)*Real.log X ^ 3 := by
  have h := p.log1
  apply (model_cost p).trans
  gcongr
  exact (stretch_range K hs).2

lemma extended_end (p : Params (stretch K S) X) (hk : 1 ≤ K) (hs : 1 ≤ S) :
    2*Real.sqrt (limit (stretch K S) X)*scale K X ≤
      S*(2*K*factor K*(X:ℝ)^(3/4:ℝ)*Real.log X ^ 3 * Real.sqrt (Real.log X)) := by
  have hx := p.big
  have l := p.log1
  have hc : 0 < stretch K S := by unfold stretch;positivity
  have ht := end_cost p hc
  apply le_of_mul_le_mul_left _ hc
  calc
    _ = K * (2*Real.sqrt (limit (stretch K S) X)*scale (stretch K S) X) := by
      unfold scale
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ K)).trans ?_
  have h1 := mul_le_mul_of_nonneg_right (stretch_range K hs).2
    (show 0 ≤ 2*stretch K S*K*(X:ℝ)^(3/4:ℝ)*Real.log X^3*Real.sqrt (Real.log X) by positivity)
  linarith only [h1]

theorem stretched_envelope (p : Params (stretch K S) X) (hk : 1 ≤ K) (hs : 1 ≤ S) (g : Good X (scale K X))
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖ft X (fun n => w n - model (level X) n) t‖ ≤
      S * budget K X + Real.sqrt (W X (limit (stretch K S) X) t) := by
  have hv : 1≤limit (stretch K S) X := by have := p.two;have := p.mid;omega
  obtain ⟨a,q,β,hq,hv',ha,hb,rfl⟩ := PrimeMid.find_fraction ht.1 hv
  let z := (a:ℝ)/q+β
  let m := if q ≤ level X then resonance X q β else 0
  have x := ModelFourier.separated_model X p.log1 hq hv' p.mid p.top ha hb
  have y := at_arc g hq hv' p.top ha hb
  have l := p.log1
  have k : ‖resonance X q β - m‖ ≤ 18*(X:ℝ)^(3/4:ℝ)*Real.log X ^ 3 := by
    unfold m
    split
    · rw [sub_self,norm_zero]; positivity
    · rename_i h
      rw [sub_zero]
      exact resonance_high (by have := p.big;omega) p.log1 (not_le.mp h) (hv'.trans p.top) β
  rw [Arc.ft_sub]
  calc
    ‖ft X w z-ft X (model (level X)) z‖ ≤ ‖ft X w z-resonance X q β‖+
        ‖resonance X q β-m‖+‖m-ft X (model (level X)) z‖ := by
      have e := norm_add_le (ft X w z-resonance X q β+(resonance X q β-m))
        (m-ft X (model (level X)) z)
      simpa only [sub_add_sub_cancel] using e.trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [norm_sub_rev m]
      have hd := factor_ge K
      have r := le_mul_of_one_le_right (show 0 ≤ S*(7*factor K+18)*(X:ℝ)^(3/4:ℝ)*Real.log X^3 by positivity) (Real.one_le_sqrt.mpr l)
      apply (add_le_add (add_le_add (y.trans (add_le_add (extended_end p hk hs) le_rfl)) k)
        (x.trans (extended_model p hs))).trans
      unfold budget SparseMid.size
      linarith only [r,mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 18*(X:ℝ)^(3/4:ℝ)*Real.log X^3)]

#print axioms extended_model
#print axioms extended_end
#print axioms stretched_envelope

end ZwsAudit.PrimeMark
end
