import ZwsCheckPrimeMarkTraceSwap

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

lemma trace_inv_phi (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, Zero.coeff q/(q:ℝ)) ≤ 4 := by
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors,
          1/(d:ℝ)^2 * (1/((q/d:ℕ):ℝ)^2) := by
      refine sum_le_sum fun q hq => ?_
      have ht := (mem_Icc.mp hq).1
      have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr ht
      have hz : (0:ℝ) < q := by exact_mod_cast ht
      refine (div_le_div_of_nonneg_right (Zero.coeff_small q) hz.le).trans ?_
      calc
        _ = (∑ d ∈ q.divisors, Zero.coeff d)/(q:ℝ)^2 := by
          rw [Zero.total_coeff]
          field_simp
        _ ≤ _ := by
          rw [sum_div]
          refine sum_le_sum fun d hd => ?_
          apply le_trans (div_le_div_of_nonneg_right (Zero.coeff_le d) (sq_nonneg (q:ℝ)))
          rw [div_mul_div_comm,one_mul,←mul_pow,←Nat.cast_mul,Nat.mul_div_cancel'
            (Nat.dvd_of_mem_divisors hd)]
    _ ≤ 4 := by
      rw [trace_swap Q (fun d j => 1/(d:ℝ)^2 * (1/(j:ℝ)^2))]
      calc
        _ ≤ ∑ d ∈ Icc 1 Q, 1/(d:ℝ)^2 * 2 := by
          refine sum_le_sum fun d _ => ?_
          rw [←mul_sum]
          exact mul_le_mul_of_nonneg_left (trace_inv_sq _) (by positivity)
        _ ≤ _ := by rw [←sum_mul];linarith only [trace_inv_sq Q]

lemma trace_mean (Q : ℕ) :
    (∑ q ∈ Icc 1 Q, (q:ℝ) * Zero.coeff q) ≤ 4*Q := by
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, Zero.coeff d := by
      refine sum_le_sum fun q _ => ?_
      rw [Zero.total_coeff,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (Zero.coeff_small q) (Nat.cast_nonneg q)
    _ = ∑ d ∈ Icc 1 Q, ∑ _j ∈ Icc 1 (Q/d), Zero.coeff d :=
      trace_swap Q (fun d _ => Zero.coeff d)
    _ ≤ ∑ d ∈ Icc 1 Q, Zero.coeff d/d * Q := by
      refine sum_le_sum fun d _ => ?_
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_comm,div_mul_eq_mul_div,
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le (Zero.coeff_nonneg d)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (trace_inv_phi Q) (by positivity)

#print axioms trace_inv_phi
#print axioms trace_mean

end ZwsAudit.PrimeMark
end
