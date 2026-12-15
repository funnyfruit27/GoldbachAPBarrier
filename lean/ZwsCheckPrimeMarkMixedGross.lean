import ZwsCheckPrimeMarkMixedEntry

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

def mixedGross (n Q K D E : ℕ) (C : ℝ) :=
  ∑ r ∈ Icc 1 D, ∑ q ∈ Icc 1 E, mixedFee n Q K r q C

def mixedTotal (n Q K D E : ℕ) :=
  ∑ _r ∈ Icc 1 D, ∑ q ∈ Icc 1 E, divisorSpill n Q K q

lemma mixed_price_split (n Q K r q : ℕ) (C : ℝ) :
    mixedFee n Q K r q C = Marked.jointCost n Q + amplify n * divisorSpill n Q K q +
      if r=1 then axisPrice n C else 0 := by
  unfold mixedFee Marked.jointCost mixedRaw mixedAdjusted amplify
  ring

lemma mixedFee_nn (n Q K r q : ℕ) (hc : 0 ≤ C) : 0 ≤ mixedFee n Q K r q C := by
  apply add_nonneg (mixed_raw_nn ..)
  split
  · exact axis_nn _ hc
  · exact le_rfl

lemma mixed_area (n Q K D E : ℕ) (hc : 0 ≤ C) :
    mixedGross n Q K D E C ≤ D * (E:ℝ) * Marked.jointCost n Q +
      amplify n * mixedTotal n Q K D E + E * axisPrice n C := by
  let W := Icc 1 E
  have hw : (W.card:ℝ) ≤ E := by simp [W,Nat.card_Icc]
  have ht : (∑ r ∈ Icc 1 D, ∑ _q ∈ W, if r=1 then axisPrice n C else 0) ≤ E * axisPrice n C := by
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (axis_nn _ hc))
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum (fun _ _ => ?_)
    rw [sum_ite_eq']
    split
    · exact le_rfl
    · exact axis_nn _ hc
  simp only [mixedGross,mixed_price_split,sum_add_distrib,← mul_sum,mixedTotal]
  refine add_le_add (add_le_add ?_ le_rfl) ht
  simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  rw [← mul_assoc]

lemma mixed_total_bound (hn : 1 ≤ n) (hc : divisorCap n K) (hv : E ≤ n) (D Q : ℕ) :
    mixedTotal n Q K D E ≤ D * ((envelope n)^2 * K^3 / (Q:ℝ)) := by
  have hh := ratio_total hn hv hc
  have := env_nn n
  simp only [mixedTotal,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,
    divisorSpill,← sum_div,← mul_sum]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg Q))
    (Nat.cast_nonneg D)
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ envelope n * (K:ℝ)^2)]

lemma mixed_total_small (he : Economy n K C) (hc : divisorCap n K)
    (hn : 1 ≤ n) (hq : 1 ≤ Q) (hd : D*K^11 ≤ Q) (hv : E ≤ n) :
    (K:ℝ)^3 * (amplify n * mixedTotal n Q K D E) ≤ n := by
  have := env_nn n
  have := log_nn n
  have hu : 0 ≤ amplify n := by unfold amplify toll;positivity
  have hk : 98 * envelope n ^ 3 * log n ≤ K := le_trans (by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (log_nn n)) he.2.2.1
  have hl : (D:ℝ)*(K:ℝ)^7 ≤ Q := by
    exact_mod_cast (Nat.mul_le_mul_left D
      (Nat.pow_le_pow_right he.1 (by decide : 7 ≤ 11))).trans hd
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mixed_total_bound hn hc hv D Q) hu) (by positivity : (0:ℝ) ≤ K^3)) ?_
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<Q)]
  unfold amplify toll
  linarith only [mul_le_mul_of_nonneg_left hk
      (by positivity : 0 ≤ (n:ℝ)*D*K^6),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]

#print axioms mixed_price_split
#print axioms mixedFee_nn
#print axioms mixed_area
#print axioms mixed_total_bound
#print axioms mixed_total_small

end ZwsAudit.PrimeMark
end
