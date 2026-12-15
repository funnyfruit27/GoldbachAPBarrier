import ZwsCheckRougherRank

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma phi_envelope (hn : 1 ≤ n) (hq : q ∈ Icc 1 n) :
    Zero.coeff q * q ≤ envelope n := by
  refine (mul_le_mul_of_nonneg_right (coeff_small q) (Nat.cast_nonneg q)).trans ?_
  rw [mul_comm,← div_eq_mul_inv,← total_coeff]
  exact (sum_le_sum_of_subset_of_nonneg (Zero.div_range hq)
    (fun i _ _ => coeff_nonneg i)).trans (level_upper hn le_rfl)

lemma factor_cost (hn : 1 ≤ n) (he : e ∈ Icc 1 n) (hj : j ∈ Icc 1 n) :
    Zero.coeff (e*j) * e ≤ envelope (n*n) * (j:ℝ)⁻¹ := by
  have hh := phi_envelope (Nat.mul_pos hn hn)
    (mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp he).1 (mem_Icc.mp hj).1,
      Nat.mul_le_mul (mem_Icc.mp he).2 (mem_Icc.mp hj).2⟩)
  rw [← div_eq_mul_inv]
  have hp := (mem_Icc.mp hj).1
  rw [le_div_iff₀ (by positivity : (0:ℝ)<j),mul_assoc,← Nat.cast_mul]
  exact hh

lemma env_squared (hn : 1 ≤ n) : envelope (n*n) ≤ 2 * envelope n := by
  rw [envelope,envelope,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  linarith [Zero.cap_nn]

theorem low_factor (hn : 1 ≤ n) (hx : X ≤ n) (hp : 1 ≤ p) :
    |factor X p| ≤ tau p * (2 * envelope n ^ 2) := by
  let g (e j : ℕ) := if e ∣ p then Zero.coeff (e*j) * e else 0
  have hnng (e j : ℕ) : 0 ≤ g e j := by
    unfold g
    split
    · exact mul_nonneg (coeff_nonneg _) (Nat.cast_nonneg _)
    exact le_rfl
  have h1 : |factor X p| ≤ ∑ q ∈ Icc 1 n, ∑ e ∈ q.divisors, g e (q/e) := by
    unfold factor block
    refine (abs_sum_le_sum_abs ..).trans ?_
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hx)
      (fun q _ _ => sum_nonneg (fun _ _ => hnng _ _)))
    refine sum_le_sum fun q _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e he => ?_)
    rw [show g e (q/e) = (if e ∣ p then Zero.coeff q * e else 0) by
      unfold g;rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)]]
    by_cases he' : e ∣ p
    · simp only [he',ite_true]
      rw [mul_one,weight,abs_mul,abs_of_nonneg (coeff_nonneg _),abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Nat.cast_nonneg _) (Zero.mob_le _))
        (coeff_nonneg _)
    simp [he']
  refine (h1.trans (by_factors n g hnng)).trans ?_
  have hsub : (Icc 1 n).filter (fun e => e ∣ p) ⊆ p.divisors :=
    fun _ hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,by omega⟩
  calc
    _ ≤ ∑ e ∈ Icc 1 n, if e ∣ p then 2 * envelope n ^ 2 else 0 := by
      refine sum_le_sum fun e he => ?_
      by_cases hd : e ∣ p
      · simp only [g,hd,ite_true]
        refine (sum_le_sum (fun j hj => factor_cost hn he hj)).trans ?_
        rw [← mul_sum]
        refine (mul_le_mul (env_squared hn)
          ((Balance.inverse_sum hn le_rfl).trans (env_big n)) (by positivity)
          (mul_nonneg (by norm_num) (env_nn _))).trans_eq ?_
        ring
      simp [g,hd]
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)

#print axioms phi_envelope
#print axioms low_factor

end ZwsAudit.Rougher
end
