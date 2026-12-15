import ZwsCheckPrimeMarkMovingBasket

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

def TailBound (n : ℕ) (C : ℝ) : Prop :=
  ∀ h : ℕ, ∀ U : Finset ℕ, (∀ p ∈ U, Twins.both n 4 p) →
    (∀ p ∈ U, h ≤ peak n p) →
    (2:ℝ)^h * ∑ p ∈ U, largeFee n p ≤ C * capacityAt n * log n ^ 1026

theorem tail_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n → TailBound n C := by
  obtain ⟨C,hC,h⟩ := weighted_tail
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (4^12),logNatTop.eventually (eventually_ge_atTop 1)]
    with n hn hl ev t U hg ht
  have ha := h (by omega : 4096 ≤ n) hl ev le_rfl hn U hg ht
  have hx : (1:ℝ) ≤ log (4:ℕ) := by
    rw [Nat.cast_ofNat]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr
      (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hc := capacity_nonneg (by omega : 2 ≤ n) ev
  exact ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg (log_nn _) (log_nn _)) (div_le_self (log_nn _) hx) _) (by positivity))

def tailCost (n h : ℕ) (C : ℝ) :=
  C * capacityAt n * log n ^ 1026 / (2:ℝ)^h

lemma tail_sum (hc : TailBound n C) (hh : ∀ p ∈ U, Twins.both n 4 p)
    (hv : ∀ p ∈ U, h ≤ peak n p) :
    ∑ p ∈ U, largeFee n p ≤ tailCost n h C := by
  rw [tailCost,le_div_iff₀ (by positivity),mul_comm]
  exact hc h U hh hv

lemma gate_sum (hc : TailBound n C) (hy : 4 ≤ y) (hu : U ⊆ Ioo 0 n) (h : ℕ) :
    ∑ p ∈ U, lossAt n y (gate y h) p ≤ 2 * tailCost n h C := by
  let V := U.filter fun p => Twins.both n 4 p ∧ h < peak n p
  have ht := tail_sum (U:=V) (h:=h) hc (fun _ hp => (mem_filter.mp hp).2.1)
    (fun _ hp => (mem_filter.mp hp).2.2.le)
  refine (sum_le_sum (fun p hp => gate_error (mem_Ioo.mp (hu hp)).1
    (mem_Ioo.mp (hu hp)).2 hy h)).trans ?_
  rw [← sum_filter,← mul_sum]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

lemma gate_replacement (hc : TailBound n C) (hy : 4 ≤ y) (hw : Piece n a b) (h : ℕ) :
    |approximationAt n a b (standard n) (gate y h) - roughCell n y a b| ≤
      2 * tailCost n h C := by
  rw [approximationAt,roughCell,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (gate_sum hc hy (contained_all hw) h))
  refine sum_le_sum fun p _ => ?_
  rw [← mul_sub,abs_mul,lossAt]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (abs_nonneg _) (span_lower ..)) (abs_nonneg _)

#print axioms tail_uniform
#print axioms tail_sum
#print axioms gate_sum
#print axioms gate_replacement

end ZwsAudit.PrimeMark
end
