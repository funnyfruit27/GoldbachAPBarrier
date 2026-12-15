import ZwsCheckSieveWide
import ZwsCheckSieveDeep
import ZwsCheckSieveSplit

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ} {P : Finset ℕ}
def highSum (n a b D : ℕ) := sift n (samples a b) (highSet n D) logWeight

theorem high_level (hl : 0 < Real.log n) (D : ℕ) :
    level (Real.log (highCut n D)) 31 = Real.log n ^ (D*130) := by
  have hy : 0 < highCut n D := pow_pos hl D
  unfold level
  rw [show 4*(↑(31:ℕ):ℝ)+6 = ↑(130:ℕ) by norm_num, mul_comm, Real.exp_nat_mul,
    Real.exp_log hy, highCut,pow_mul]

theorem high_total (hD : 1 ≤ D) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Window n a b →
    highSum n a b D ≤ 2 * expected a b * density (localMass n) (highSet n D) +
      K*n/Real.log n^2 := by
  let A := D*130
  obtain ⟨K,hK,h⟩ := high_ap A (A+2)
  refine ⟨K,hK,?_⟩
  filter_upwards [h, (high_limit hD).eventually (eventually_gt_atTop 1)] with n hn ht
  intro he a b hw
  have hl : 0 < Real.log n := by linarith [hw.high]
  have hy := Real.log_pos ht
  have hx := high_level hl D
  have hu : ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ level (Real.log (highCut n D)) 31 →
      |AP n (samples a b) logWeight q - expected a b * localMass n q| ≤ K*n/Real.log n^(A+2) := by
    rw [hx]
    exact hn hw
  have hp := prime_head_cutoff (zero_lt_one.trans ht) (Subset.refl (highSet n D))
  have hwgt : ∀ p ∈ samples a b, 0 ≤ logWeight p := fun p _ => Real.log_natCast_nonneg p
  have he0 := (expected_range hw).1
  have hw' := sieve_fundamental 31 (budget31.trans (by norm_num)) hy hp he hwgt
    he0 (by positivity) hu
  have hr : level (Real.log (highCut n D)) 31 * (K*n/Real.log n^(A+2)) = K*n/Real.log n^2 := by
    rw [hx,pow_add]
    change Real.log n ^ A * _ = _
    field_simp
  rw [hr] at hw'
  have hs := (abs_le.mp hw').2
  have hv : 0 ≤ density (localMass n) (highSet n D) :=
    prod_nonneg fun p hv => sub_nonneg.mpr
      ((mass_bounds he (hp p hv).1).2.1.trans (by norm_num))
  unfold highSum
  linarith only [hs,mul_le_mul_of_nonneg_right
    (show 2*budget 31 ≤ 1 by linarith [budget31]) (mul_nonneg he0 hv)]

#print axioms high_level
#print axioms high_total

end ZwsAudit.Sieve
end
