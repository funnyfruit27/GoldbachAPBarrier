import ZwsCheckPrimeMarkSharpIntegral
import ZwsCheckPrimeMarkSharpEnvelope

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



structure SharpAt (K S : ℝ) (X : ℕ) : Prop where
  hk : 1 ≤ K
  hs : 1 ≤ S
  h : Good X (scale K X)
  p : Params (stretch K S) X

def sharpConv (X a b : ℕ) := conv X (mask a b) (fun i => w i - model (level X) i)
def sharpBad (X : ℕ) (S : ℝ) (a b : ℕ) :=
  (range (6*X+1)).filter (fun n => (X:ℝ)/S/256 ≤ |sharpConv X a b n|)

lemma either_mask (hx : 4096 ≤ X) (a b : ℕ) :
    ∑ i ∈ range (3*X+1), mask a b i ^ 2 ≤ 24*(X:ℝ)*Real.log X := by
  rcases lt_or_ge a b with h|h
  · exact broad_mask hx h
  have e : ∀ i : ℕ, mask a b i = 0 := fun i => ite_eq_right (by omega)
  simp only [e, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
  have l := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast (by omega : 1 ≤ X))
  positivity

theorem mask_count (t : SharpAt K S X) (a b : ℕ) :
    ((sharpBad X S a b).card : ℝ) ≤ 16777216*(SparseMid.size K)^2*SparseMid.rate X*S^4 := by
  let U := sharpBad X S a b
  have sub : U ⊆ range (6*X+1) := filter_subset _ _
  have hx := t.p.big
  have xp : 0 < (X:ℝ) := by positivity
  have sp : 0 < S := zero_lt_one.trans_le t.hs
  have lp : 0 < Real.log X := zero_lt_one.trans_le t.p.log1
  have lower := record_sum sub (r:=sharpConv X a b) (L:=(X:ℝ)/S)
    (fun i hi => (mem_filter.mp hi).2)
  have bnd := scaled_dual (f:=mask a b) (div_pos xp sp) (mul_pos sp lp)
    (record_norm sub (sharpConv X a b)) (record_square sub (sharpConv X a b))
    (stretched_envelope t.p t.hk t.hs t.h)
  have hw := stretched_integral t.hk t.hs t.h t.p
  have hm := either_mask hx a b
  have hw' : 1000000000*(S*log X)*(∫ v in (0:ℝ)..1, W X (limit (stretch K S) X) v)
      ≤ (X:ℝ)/S := by
    rw [le_div_iff₀ sp]
    linarith only [hw]
  rw [show 24*(X:ℝ)*Real.log X = 24*((X:ℝ)/S)*(S*Real.log X) by field_simp] at hm
  apply le_of_mul_le_mul_right _ (div_pos xp sp)
  apply (absorb (div_pos xp sp) (mul_pos sp lp) (Nat.cast_nonneg _) hm hw'
    (lower.trans bnd)).trans_eq
  have e : ((X:ℝ)^(3/4:ℝ))^2 = Real.sqrt X * X := by
    rw [←Real.rpow_mul_natCast xp.le,Real.sqrt_eq_rpow,←Real.rpow_add_one xp.ne']
    norm_num
  rw [budget,SparseMid.rate,mul_pow S,mul_pow,Real.sq_sqrt lp.le,mul_pow,mul_pow,e]
  field_simp

#print axioms either_mask
#print axioms mask_count

end ZwsAudit.PrimeMark
end
