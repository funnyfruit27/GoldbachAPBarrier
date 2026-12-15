import ZwsCheckPrimeMarkSharpSigns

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



lemma broad_mask (hx : 4096 ≤ X) (p : a < b) :
    ∑ i ∈ range (3*X+1), mask a b i ^ 2 ≤ 24*(X:ℝ)*Real.log X := by
  have xp : 0 < (X:ℝ) := by positivity
  apply (mask_loss (X:=X) p).trans
  have l : Real.log (3*X:ℕ) ≤ 2*Real.log X := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) xp.ne']
    have q := Real.log_le_log (by norm_num : (0:ℝ) < 3)
      (show (3:ℝ) ≤ X by exact_mod_cast (by omega : 3 ≤ X))
    linarith only [q]
  apply (mul_le_mul_of_nonneg_left l
    (show 0 ≤ 4*(↑(3*X:ℕ):ℝ) by positivity)).trans_eq
  push_cast
  ring

def stretch (K S : ℝ) := K * Real.sqrt S

lemma stretch_formula (K : ℝ) (hs : 1 ≤ S) :
    factor (stretch K S) = 1 + (factor K - 1) * S := by
  rw [factor,factor,stretch,mul_pow K,Real.sq_sqrt (zero_le_one.trans hs)]
  ring

lemma stretch_bottom (hk : 1 ≤ K) (hs : 1 ≤ S) :
    1000000000*((2*Real.pi)^2*96*K^2) * S^2 ≤ factor (stretch K S)^2 := by
  let A := 1000000000*((2*Real.pi)^2*96*K^2)
  have h0 : (1:ℝ) ≤ (2*Real.pi)^2 :=
    one_le_pow₀ (by linarith only [Real.pi_gt_three] : 1 ≤ 2*Real.pi)
  have h1 : 1 ≤ A := by
    have he := mul_le_mul (show (1:ℝ) ≤ (2*Real.pi)^2 * 96 by linarith) (one_le_pow₀ hk (n:=2))
      zero_le_one (by positivity)
    unfold A
    linarith
  have h2 : 0 ≤ A*S := mul_nonneg (zero_le_one.trans h1) (zero_le_one.trans hs)
  have h3 : A*S ≤ factor (stretch K S) := by
    rw [stretch_formula K hs]
    unfold A factor
    linarith
  have h4 := mul_le_mul_of_nonneg_right (le_self_pow₀ h1 (by decide : (2:ℕ) ≠ 0)) (sq_nonneg S)
  rw [← mul_pow] at h4
  exact h4.trans (pow_le_pow_left₀ h2 h3 2)

lemma stretch_range (K : ℝ) (hs : 1 ≤ S) :
    factor K ≤ factor (stretch K S) ∧ factor (stretch K S) ≤ S*factor K := by
  rw [stretch_formula K hs]
  have h := factor_ge K
  constructor <;> nlinarith

lemma stretch_params (p : Params K X) (hs : 1 ≤ S)
    (hh : (S * factor K)*log X^3 ≤ Real.sqrt X) :
    Params (stretch K S) X := by
  have hl := p.log1
  have hx := p.big
  have hv : 0 ≤ log X := by linarith
  have hr := stretch_range K hs
  have hm : limit K X ≤ limit (stretch K S) X := by
    unfold limit
    exact Nat.floor_mono (by gcongr;exact hr.1)
  have h0 : 2 ≤ limit (stretch K S) X := by have := p.mid;have := p.two;omega
  refine ⟨p.big,hl,p.two,p.low,p.mid.trans hm,?_,?_⟩
  · have h1 := (mul_le_mul_of_nonneg_right hr.2 (pow_nonneg hv 3)).trans hh
    have ht := (lim_up (stretch K S) X).trans (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg X))
    rw [Real.mul_self_sqrt (by positivity)] at ht
    exact_mod_cast ht
  have h2 : (2:ℝ) ≤ limit (stretch K S) X := by exact_mod_cast h0
  have h3 := Nat.lt_floor_add_one (Real.sqrt X * (factor (stretch K S)*log X^3))
  change _ < (limit (stretch K S) X:ℝ)+1 at h3
  linarith

#print axioms broad_mask
#print axioms stretch_formula
#print axioms stretch_bottom
#print axioms stretch_range
#print axioms stretch_params

end ZwsAudit.PrimeMark
end
