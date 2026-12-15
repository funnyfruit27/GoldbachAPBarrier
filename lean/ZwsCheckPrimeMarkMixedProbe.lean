import ZwsCheckPrimeMarkRightPrice

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def rightBox (n l : ℕ) := Sweep.box (cut n (primaryLevel l)) (shortCut n l) (rightSize n l)
def rightCoef (n l k : ℕ) (f : Finset ℕ → ℝ) :=
  mixCoeff n (rightCut n l) (capAt l) k f
def rightSurvey (n l j k : ℕ) (f : Finset ℕ → ℝ) :=
  ∑ p ∈ bin n l j, f (rightLabel n l k p) * gain n l p
def rightTest (n l j k : ℕ) (f : Finset ℕ → ℝ) :=
  testSum (rightBox n l) (rightCoef n l k f) n (bin n l j) (modelValue n)

lemma chip_price {f : Finset ℕ → ℝ} (hf : ranked f) (hk : k ≤ l)
    (hl : 0 < log n) (hd : shortCut n l ≤ standard n) {v : ℕ × ℕ}
    (hv : v ∈ rightBox n l) : |rightCoef n l k f v| ≤ boost l := by
  have hx := (mem_product.mp (mem_erase.mp hv).2).1
  have he := (mem_Icc.mp (mem_filter.mp hx).1).2.trans hd
  have hu : standard n ≤ n := by rw [std_cut];exact cut_dec n (by decide : 0 ≤ 2)
  rw [rightCoef,mixCoeff,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (chip_abs hl (he.trans hu))).trans
    (tag_bound hf hk _ _)

lemma mixed_bound {f : Finset ℕ → ℝ} (hf : ranked f) (hk : k ≤ l)
    (hl : 64 ≤ l) (hL : 0 < log n) (hy : 1 ≤ rightCut n l) (hd : shortCut n l ≤ standard n)
    (ha : distribution n (primaryLevel l) j (secondLevel l+1) (start n) (stop n) ε) :
    |rightTest n l j k f| ≤ boost l * (ε * capacityAt n) := by
  have ht : Sweep.Allowed n (primaryLevel l) (secondLevel l+1) (rightBox n l) :=
    box_ok (right_fits hl hy)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (variation_bound ha ht) (boost_pos l).le)
  change |testSum _ _ n (bin n l j) _| ≤ boost l * Sweep.variation _ n (bin n l j) _
  simp only [testSum,testAt,sum_mul,Sweep.variation,mul_assoc]
  rw [sum_comm,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v hv => ?_)
  rw [← mul_sum,abs_mul]
  exact mul_le_mul_of_nonneg_right (chip_price hf hk hL hd hv) (abs_nonneg _)

lemma value_change {f : Finset ℕ → ℝ} (hf : ranked f) (hp : p ∈ bin n l j)
    (hl : 0 < log n) (hy : 1 ≤ rightCut n l) (hd : 1 ≤ shortCut n l) (k : ℕ) :
    |testAt (rightBox n l) (rightCoef n l k f) n p * modelValue n p -
      f (rightLabel n l k p) * gain n l p| ≤ blendCost (primaryLevel l) * log n := by
  have hh : node n (primaryLevel l) (n-p) := node_at (full n) hp true
  have ht := pair_cost (full n) hp hl (shortCut n l) false
  rw [show east false (shortCut n l) = 1 by rfl,probe_one _ hh.1,mul_one] at ht
  rw [rightBox,rightCoef,← mix_expand (K:=capAt l) (E:=rightSize n l) hf hp hd hh.2.2.2.2 hy le_rfl k,
    mul_comm (probe ..),mul_assoc,rightLabel,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf.2 _)).trans ht

#print axioms chip_price
#print axioms mixed_bound
#print axioms value_change

end ZwsAudit.PrimeMark
end
