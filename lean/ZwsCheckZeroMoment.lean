import ZwsCheckZeroPackets

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

/- Uses the Ramanujan norm estimate and three-quarters totient bound of
   lixiang90 and contributors. The pointwise divisor splitting below works on a single n. -/
def decay (j : ℕ) := (j:ℝ)^(-(11/8):ℝ)
def cap : ℝ := 16 * ∑' j, decay j

theorem decay_nn (j : ℕ) : 0 ≤ decay j := by unfold decay; positivity
theorem decay_sum : Summable decay := by
  change Summable (fun j : ℕ => (j:ℝ)^(-(11/8):ℝ))
  simpa [Real.rpow_neg (Nat.cast_nonneg _)] using
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ)<11/8)

theorem cap_nn : 0 ≤ cap := mul_nonneg (by norm_num) (tsum_nonneg decay_nn)

theorem totient_decay (hq : 1 ≤ q) :
    1 / (q.totient:ℝ)^2 ≤ 16 / (q:ℝ)^(3/2:ℝ) := by
  have hx : (0:ℝ) < q := by exact_mod_cast hq
  have hy : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hh := pow_le_pow_left₀ (by positivity) (rpow_three_quarters_le_four_mul_totient hq) 2
  rw [← Real.rpow_natCast ((q:ℝ)^(3/4:ℝ)) 2,← Real.rpow_mul hx.le] at hh
  norm_num at hh
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)

theorem factor_point (hq : 1 ≤ q) (n : ℕ) :
    (q:ℝ)^(1/8:ℝ) * |singularTermBinary q n| ≤
      16 * (n.gcd q:ℝ) * decay q := by
  have hx : (0:ℝ) < q := by exact_mod_cast hq
  have hy : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hg := (Complex.abs_re_le_norm _).trans (norm_ramanujanSum_le_gcd hq (-(n:ℤ)))
  simp only [Int.natAbs_neg,Int.natAbs_natCast] at hg
  have hm : |(ArithmeticFunction.moebius q:ℝ)^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    change mob q ^ 2 ≤ 1
    nlinarith [abs_le.mp (mob_le q)]
  have hc := (div_le_div_of_nonneg_right hm (sq_nonneg _)).trans (totient_decay hq)
  rw [singularTermBinary,ite_eq_right (by omega : q ≠ 0),abs_mul,abs_div,abs_of_pos (sq_pos_of_pos hy)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hc hg (abs_nonneg _) (by positivity))
    (by positivity : 0 ≤ (q:ℝ)^(1/8:ℝ))).trans (le_of_eq ?_)
  have ht : (q:ℝ)^(1/8:ℝ) * ((q:ℝ)^(3/2:ℝ))⁻¹ = decay q := by
    rw [← Real.rpow_neg hx.le,← Real.rpow_add hx]
    norm_num [decay]
  rw [← ht]
  ring

theorem decay_dvd (hd : 1 ≤ d) (hq : d ∣ q) :
    (d:ℝ) * decay q ≤ decay (q/d) := by
  have hx : (1:ℝ) ≤ d := by exact_mod_cast hd
  have he : decay q = decay d * decay (q/d) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hq]
    simp only [decay,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg _)]
  have ht : (d:ℝ) * decay d ≤ 1 := by
    have hg : (0:ℝ) < d := by linarith
    calc
      _ = (d:ℝ)^(1+ -(11/8):ℝ) := by rw [Real.rpow_add hg,Real.rpow_one]; rfl
      _ ≤ (d:ℝ)^(0:ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ = 1 := Real.rpow_zero _
  rw [he,← mul_assoc]
  exact mul_le_of_le_one_left (decay_nn _) ht

theorem point_bound (hn : 1 ≤ n) (q : ℕ) :
    (q:ℝ)^(1/8:ℝ) * |singularTermBinary q n| ≤
      16 * decay (q / (n.gcd q)) := by
  by_cases hq : q = 0
  · rw [hq,singularTermBinary_zero,abs_zero,mul_zero]
    exact mul_nonneg (by norm_num) (decay_nn _)
  refine (factor_point (by omega : 1 ≤ q) n).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (decay_dvd (Nat.gcd_pos_of_pos_left q hn) (Nat.gcd_dvd_right n q)) (by norm_num)

#print axioms factor_point
#print axioms point_bound

end ZwsAudit.Zero
end
