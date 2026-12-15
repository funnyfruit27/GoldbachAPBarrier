import ZwsCheckSieveWeighted

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ} {u v c K : ℝ} {P : Finset ℕ}
def LongEnough (n a b : ℕ) (v : ℝ) : Prop :=
  (n:ℝ) / Real.log n ^ v ≤ expected a b
def unitScale (n : ℕ) (v : ℝ) := (n:ℝ) / Real.log n ^ v / Real.log n

theorem reserve_small (K : ℝ) (hε : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, K*Real.log (Real.log n) ≤ ε*(Real.log n)^δ := by
  have hs := (isLittleO_log_rpow_rpow_atTop (1:ℝ) hd).tendsto_div_nhds_zero
  have ht := ((tendsto_const_nhds (x := K)).mul hs).eventually
    (gt_mem_nhds (show K*0 < ε by simpa))
  filter_upwards [logNatTop.eventually ht,
    logNatTop.eventually (eventually_gt_atTop 0)] with n hn hl
  change K*((Real.log (Real.log n))^(1:ℝ)/(Real.log n)^δ)<ε at hn
  rw [Real.rpow_one,← mul_div_assoc,div_lt_iff₀ (Real.rpow_pos_of_pos hl _)] at hn
  exact hn.le

theorem reserve_eq (hl : 0 < Real.log n) (u v K : ℝ) :
    Real.log n ^ u * (K * scale n) = unitScale n v * (K / Real.log n ^ (gain-u-v)) := by
  have h : Real.log n ^ (1 + gain) = Real.log n * Real.log n ^ u *
      Real.log n ^ v * Real.log n ^ (gain-u-v) := by
    conv_lhs => rw [show 1 + gain = 1 + u + v + (gain-u-v) by ring]
    rw [Real.rpow_add hl, Real.rpow_add hl (1+u), Real.rpow_add hl 1, Real.rpow_one]
  rw [scale,h,unitScale]
  field_simp

theorem unit_le (_hw : Window n a b) (hl : LongEnough n a b v) :
    unitScale n v ≤ mainTerm n a b :=
  div_le_div_of_nonneg_right hl (Real.log_natCast_nonneg _)

theorem unit_nonneg (n : ℕ) (v : ℝ) : 0 ≤ unitScale n v :=
  div_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Real.log_natCast_nonneg _) _))
    (Real.log_natCast_nonneg _)

theorem reserve (huv : u + v < gain) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Window n a b → LongEnough n a b v →
    ∀ P ⊆ head (Real.log n), Real.log n ^ u * (K * scale n) ≤ ε * model n a b P := by
  obtain ⟨c,hc,hd⟩ := density_uniform
  filter_upwards [hd, reserve_small K (mul_pos hε hc)
    (show 0 < gain-u-v by linarith)] with n h hrem
  intro he a b hw hl P hP
  have h0 : 0 < Real.log n := by linarith [hw.high]
  have h1 : 0 < Real.log (Real.log n) := Real.log_pos (by linarith [hw.high])
  have h2 : 1 ≤ sigma n := by rw [sigma_eq]; exact singularSeries_lower n
  have h3 : c ≤ Real.log (Real.log n) * density (localMass n) P :=
    (le_mul_of_one_le_right hc.le h2).trans (h he P hP)
  have h4 : K / Real.log n ^ (gain-u-v) ≤ ε * density (localMass n) P := by
    apply le_of_mul_le_mul_left _ h1
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    rw [mul_comm (Real.log (Real.log n)), mul_left_comm (Real.log (Real.log n))]
    exact hrem.trans (by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hε.le) (by positivity))
  rw [reserve_eq h0 u v K, model, mul_left_comm ε]
  exact mul_le_mul (unit_le hw hl) h4 (by positivity) (main_nonneg hw)

#print axioms reserve_small
#print axioms reserve_eq
#print axioms reserve

end ZwsAudit.Sieve
end
