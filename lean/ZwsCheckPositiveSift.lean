import ZwsCheckPositiveDens
import ZwsCheckPositiveEncoding

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def picked (n a b : ℕ) := sift n (samples a b) (pool n) logWeight
def counted (n a b : ℕ) (J : Finset (Finset ℕ)) := approx n (samples a b) J logWeight

theorem upper_choice (hw : Window n a b) (ev : Even n) (hv : 1 ≤ gauge n)
    (hs : (1:ℝ) < small n) (hd : depthCut n ≤ a) (he : 0 ≤ x) (hr : GoodRows n a b x) :
    ∃ J : Finset (Finset ℕ), (∀ S ∈ J, S ⊆ pool n) ∧ (∀ S ∈ J, modulus S ≤ depthCut n) ∧
      (∀ r, Sieve.density (flag r) (pool n) ≤ alt J (flag r)) ∧
      |picked n a b - expected a b * massV n| ≤
        2*budget 40*(expected a b * massV n) + depthCut n * x ∧
      counted n a b J - picked n a b ≤
        4*budget 40*(expected a b * massV n) + 2*depthCut n * x := by
  have hx := Real.log_pos hs
  have hp (q : ℕ) (hq : q ∈ pool n) := (pool_spec n q hq).2
  have hP (q : ℕ) (hq : q ∈ pool n) : Nat.Prime q ∧ ltSum q ≤ Real.log (small n) :=
    ⟨hp q hq,Real.log_le_log (by exact_mod_cast (hp q hq).pos)
      (Nat.cast_le.mpr (pool_spec n q hq).1)⟩
  obtain ⟨h,hh,f,hf⟩ := partition_exists _ hP
  refine ⟨Sieve.top (pool n) f 40,fun _ hS => mem_powerset.mp (mem_filter.mp hS).1,
    top_le hh hx.le hp hf (depth_eq hv).le,top_bracket hh hx.le hp hf 40,?_⟩
  have h0 : 0 ≤ expected a b := sub_nonneg.mpr (Nat.cast_le.mpr hw.sorted)
  have hm : budget 40 ≤ 1/2 := budget40.trans (by norm_num)
  have hu (q : ℕ) (hq : 1 ≤ q) (hz : (q:ℝ) ≤ level (Real.log (small n)) 40) :=
    hr b hw.sorted le_rfl q hq (le_trans (Nat.cast_le.mp (hz.trans (depth_eq hv).le)) hd)
  have hsift := sieve_fundamental 40 hm hx hP ev
    (fun p (_ : p ∈ samples a b) => (show 0 ≤ logWeight p from Real.log_natCast_nonneg _))
    h0 he hu
  have hdisc := (abs_le.mp (discrepancy hh hx.le hp hf (top_sub _ _ 40) he hu)).2
  rw [depth_eq hv] at hsift hdisc
  have ha (i) (hi : i ∈ pool n) := mass_bounds ev (hp i hi)
  have hb := partition_weight (a := localMass n) hx hf hp (fun i hi => (ha i hi).2.2)
  have htop := (bracket_error (t':=ltSum) 40 hh hx.le
    (fun i hi => ⟨(ha i hi).1,(ha i hi).2.1⟩)
    (fun i hi => ⟨prime_log (hp i hi),(hf i hi).1⟩) hb hm).2
  refine ⟨hsift,?_⟩
  unfold counted picked massV
  linarith only [hdisc,(abs_le.mp hsift).1,mul_le_mul_of_nonneg_left htop h0]

#print axioms upper_choice

end ZwsAudit.Positive
end
