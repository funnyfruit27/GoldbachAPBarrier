import ZwsCheckWindowsHarmonic
import ZwsCheckZeroMoment

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Windows
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma totient_expansion (hd : d ∈ band n) :
    (d.totient:ℝ)⁻¹ =
      ∑ k ∈ band n, if k ∣ d then Zero.coeff k * (d:ℝ)⁻¹ else 0 := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hd
  have he : (band n).filter (fun k => k ∣ d) = d.divisors := by
    ext k
    rw [mem_filter,Nat.mem_divisors,band,mem_Icc]
    exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 ha,(Nat.le_of_dvd ha h.1).trans hb⟩,h.1⟩⟩
  rw [← sum_filter,he,← sum_mul,total_coeff]
  have hp : (d:ℝ) ≠ 0 := by positivity
  rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hp,one_mul]

lemma coeff_tail (hk : 1 ≤ k) :
    Zero.coeff k / (k:ℝ) ≤ 16 * decay k := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht : (0:ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  have hl : (k.totient:ℝ) ≤ k := by exact_mod_cast Nat.totient_le k
  calc
    _ ≤ (k.totient:ℝ)⁻¹ / k.totient :=
      (div_le_div_of_nonneg_right (coeff_small k) (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) ht hl)
    _ = 1 / (k.totient:ℝ)^2 := by ring
    _ ≤ 16 / (k:ℝ)^(3/2:ℝ) := totient_decay hk
    _ ≤ _ := by
      rw [div_eq_mul_inv,← Real.rpow_neg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp
        (by norm_num : -(3/2:ℝ) ≤ -(11/8:ℝ))) (by norm_num)

theorem phi_total (n : ℕ) (ht : 0 ≤ T) :
    ∑ d ∈ late n T, (d.totient:ℝ)⁻¹ ≤ Zero.cap * (1+T) := by
  rw [sum_congr rfl (fun d hd => totient_expansion (late_sub n T hd)),sum_comm]
  refine (sum_le_sum (g:=fun k => 16 * decay k * (1+T)) fun k hk => ?_).trans ?_
  · have hp := (in_band hk).1
    rw [← sum_filter,← mul_sum]
    calc
      _ ≤ Zero.coeff k * ((1+T)/k) := mul_le_mul_of_nonneg_left
        (inverse_portion n ht hp) (coeff_nonneg _)
      _ = Zero.coeff k / (k:ℝ) * (1+T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (coeff_tail hp) (by positivity)
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (decay_sum.sum_le_tsum _ fun _ _ => decay_nn _) (by norm_num : (0:ℝ) ≤ 16)) (by positivity)

#print axioms totient_expansion
#print axioms coeff_tail
#print axioms phi_total

end ZwsAudit.Windows
end
