import ZwsCheckAbelTotal

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Abel
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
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
open ZwsAudit.Pivot hiding Remaining
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

structure Room (z n : ℕ) : Prop where
  large : 4 ≤ z
  small : z ≤ n
  mature : log n ≤ log z ^ 2

lemma Room.one (r : Room z n) : 1 ≤ log z := unit_log r.large

lemma Room.hi (r : Room z n) : 1 ≤ z := le_trans (by decide) r.large

lemma Room.pos (r : Room z n) : 0 < log z := zero_lt_one.trans_le r.one

lemma Room.clip (r : Room z n) : log n / log z ≤ log z := by
  rw [div_le_iff₀ r.pos,← sq]
  exact r.mature

lemma Room.discount (r : Room z n) (ha : a ≤ n) :
    2/(z:ℝ)*log a ≤ 2*log z := by
  have hz := r.hi
  calc
    _ = 2*(log a / (z:ℝ)) := by ring
    _ ≤ 2*(log n / log z) := by
      exact mul_le_mul_of_nonneg_left (div_le_div₀ (log_nn _) (log_order ha) r.pos
        (log_le_self (by positivity))) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left r.clip (by norm_num)

lemma Room.spent (r : Room z n) (ha : a ∈ Icc 1 n) (hX : X ∈ Icc 1 n) :
    |∑ p ∈ Nat.primesLE X, primeWeight p * adjust (Crown.screen z*a) X p| ≤
      (6+4*toll)*log z := by
  obtain ⟨ha1,ha2⟩ := mem_Icc.mp ha
  obtain ⟨hx1,hx2⟩ := mem_Icc.mp hX
  refine (adjustment r.large ha1 X).trans ?_
  have hh := (abs_le.mp (first_prime hx1)).2
  have hu : 2/(z:ℝ)*weightSum X ≤ 2/(z:ℝ)*log X+2*toll := by
    have ht := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2/(z:ℝ))
    have hm := mul_le_mul_of_nonneg_right (div_le_self (by norm_num : (0:ℝ) ≤ 2)
      (by exact_mod_cast r.hi : (1:ℝ) ≤ z)) toll_pos.le
    linarith only [ht,hm]
  linarith only [hu,r.discount ha2,r.discount hx2,(abs_le.mp (first_prime r.hi)).2,
    le_mul_of_one_le_right toll_pos.le r.one]

#print axioms Room.clip
#print axioms Room.discount
#print axioms Room.spent

end ZwsAudit.Abel
end
