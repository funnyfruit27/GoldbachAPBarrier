import ZwsCheckRougherMean

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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

variable {f : ℕ → ℝ}

def mixedValue (n a b Q M : ℕ) (f : ℕ → ℝ) :=
  ∑ p ∈ arena n a b, baseValue n Q p * f ((n-p).gcd M)

lemma Colors.difference (hf : Colors f) (h : Ready n Q C T) (hw : Piece n a b) (M : ℕ) :
    (mixedValue n a b Q M f - restricted n a b Q (mask M Q f))^2 ≤
    (n:ℝ)^2 * (4356 * envelope n ^ 14 * price n (heavy M Q)) := by
  let v := fun m : ℕ => f (m.gcd M) - stencil Q (mask M Q f) m
  have hs := contained h hw
  have he : mixedValue n a b Q M f - restricted n a b Q (mask M Q f) =
      ∑ p ∈ arena n a b, baseValue n Q p * v (n-p) := by
    rw [mixedValue,restricted,arena,← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by unfold v baseValue filtered;ring
  rw [he]
  have hv := (reflect_mean hs v).trans (hf.moment h.pos M Q)
  refine (sum_mul_sq_le_sq_mul_sq _ (baseValue n Q) (fun p => v (n-p))).trans ?_
  exact (mul_le_mul (base_mean h hs) hv (by positivity) (by positivity)).trans_eq (by ring)

lemma exponent_pay (hs : slack n Q (2*j+29) α) (hl : 1 < log n) (hq : 1 ≤ Q) :
    log n ^ (40+2*j) ≤ (Q:ℝ)^(α/2:ℝ) := by
  have hu : ((40+2*j:ℕ):ℝ) * log (log n) ≤ log Q * (α/2) := by
    unfold slack at hs
    push_cast at hs ⊢
    linarith only [hs]
  have hh := exp_le_exp.mpr hu
  rwa [exp_nat_mul,exp_log (by linarith : 0 < log n),
    ← Real.rpow_def_of_pos (by positivity : (0:ℝ)<Q)] at hh

theorem Colors.cheaper (hf : Colors f) (h : Ready n Q C T) (hw : Piece n a b)
    (hs : slack n Q (2*j+29) α) (M : ℕ)
    (hh : (Q:ℝ)^(α/2:ℝ) * (4356 * envelope n ^ 14 * price n (heavy M Q)) ≤ log n ^ 40) :
    |mixedValue n a b Q M f - restricted n a b Q (mask M Q f)| ≤ allowance n j := by
  let y := mixedValue n a b Q M f - restricted n a b Q (mask M Q f)
  have hl : 1 < log n := lt_of_lt_of_le (by norm_num) h.high
  have hp : 0 < log n := by linarith
  rw [allowance,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (Nat.cast_nonneg n)
  rw [mul_pow,sq_abs]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < log n ^ 40)
  calc
    _ = log n ^ (40+2*j) * y^2 := by unfold y;rw [pow_add,mul_comm 2,pow_mul];ring
    _ ≤ (Q:ℝ)^(α/2:ℝ) * ((n:ℝ)^2 * (4356 * envelope n ^ 14 * price n (heavy M Q))) :=
      mul_le_mul (exponent_pay hs hl h.startQ) (hf.difference h hw M) (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm _ ((n:ℝ)^2),mul_comm (log n ^ 40)]
      exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

#print axioms Colors.difference
#print axioms exponent_pay
#print axioms Colors.cheaper

end ZwsAudit.Rougher
end
