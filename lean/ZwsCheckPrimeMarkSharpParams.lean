import ZwsCheckPrimeMarkSharpBlock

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



lemma prep_major (g : PrimeMid.GRH) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X : ℕ in atTop, Good X (scale K X) := by
  obtain ⟨K,hk,h⟩ := good_eventually g
  refine ⟨K+1, by linarith, ?_⟩
  filter_upwards [h] with X hx
  have u : scale K X ≤ scale (K+1) X := by unfold scale; gcongr; linarith
  exact ⟨hx.1,hx.2.1,hx.2.2.1.trans u,fun q _ hq χ m hm =>
    (hx.2.2.2 q hq χ m hm).trans u⟩

theorem sharp_eventually (g : PrimeMid.GRH) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X : ℕ in atTop, ∀ S : ℝ, 1 ≤ S →
      S ≤ (X:ℝ)^(1/8:ℝ) → SharpAt K S X := by
  obtain ⟨K,hk,hh⟩ := prep_major g
  refine ⟨K,hk,?_⟩
  filter_upwards [params K,hh, Tune.logs_small 3 (factor K) (by norm_num : (0:ℝ)<3/8)] with X p h hf
  intro S hs hu
  refine ⟨hk,hs,h,stretch_params p hs ?_⟩
  have hx := p.big
  have hl := p.log1
  have hd := factor_ge K
  rw [mul_assoc,Real.sqrt_eq_rpow,show (1/2:ℝ)=1/8+3/8 by norm_num,Real.rpow_add (by positivity)]
  exact mul_le_mul hu hf (by positivity) (by positivity)

#print axioms prep_major
#print axioms sharp_eventually

end ZwsAudit.PrimeMark
end
