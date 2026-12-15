import ZwsCheckPrimeMarkMovingSquare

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

def logUnit (n A : ℕ) := capacityAt n / log n^A

lemma tail_log (hL : 1 ≤ log n) (hn : 2 ≤ n) (ev : Even n) (hc : 0 ≤ C)
    (hp : log n^(A+1026) ≤ (2:ℝ)^h) :
    tailCost n h C ≤ C * logUnit n A := by
  have hs := capacity_nonneg hn ev
  have hv := zero_lt_one.trans_le hL
  rw [tailCost,logUnit,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_assoc _ (log n ^ 1026),← pow_add,add_comm 1026]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

lemma square_log (hL : 1 ≤ log n) (hn : 2 ≤ n) (ev : Even n)
    (hp : log n^(A+1026) ≤ (2:ℝ)^h) (hy : 2^(4*h) ≤ y) :
    squareCost n y h ≤ 2*factorFee * logUnit n A := by
  have hx : (n:ℝ) ≤ capacityAt n :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (sigma_ge hn ev)
  have hv := zero_lt_one.trans_le hL
  have hw : (4:ℝ)^h * 2^h ≤ y := by
    have he : (4:ℝ)^h * 2^h = 2^(3*h) := by rw [pow_mul,← mul_pow];norm_num
    rw [he]
    exact (pow_le_pow_right₀ (by norm_num) (by omega : 3*h ≤ 4*h)).trans
      (by exact_mod_cast hy)
  have hy' : 0 < (y:ℝ) := lt_of_lt_of_le (by positivity) hw
  have hu : log n^2 * log n^A * (4:ℝ)^h ≤ y := by
    rw [← pow_add,mul_comm]
    exact (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hL
      (by omega : 2+A ≤ A+1026)).trans hp) (by positivity : 0 ≤ (4:ℝ)^h)).trans hw
  have hf := fee_nonneg
  rw [squareCost,logUnit,← mul_div_assoc,div_mul_eq_mul_div,← mul_div_assoc,
    div_le_div_iff₀ hy' (by positivity)]
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul hx hu (by positivity) (capacity_nonneg hn ev))
    (by positivity : 0 ≤ 2*factorFee)
  linarith only [hm]

lemma pay_log (hn : 2 ≤ n) (ev : Even n) (A : ℕ) :
    allowance n A ≤ logUnit n A :=
  div_le_div_of_nonneg_right
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (sigma_ge hn ev))
    (pow_nonneg (log_nn n) A)

lemma logUnit_absorb (he : 0 < ε) (hL : 0 < log n)
    (hx : C/ε ≤ log n) (hn : 2 ≤ n) (ev : Even n) (A : ℕ) :
    C * logUnit n (A+1) ≤ ε * logUnit n A := by
  rw [logUnit,logUnit,pow_succ,div_mul_eq_div_div,← mul_div_assoc,
    div_le_iff₀ hL,mul_right_comm ε]
  exact mul_le_mul_of_nonneg_right (by linarith only [(div_le_iff₀ he).mp hx])
    (div_nonneg (capacity_nonneg hn ev) (by positivity))

#print axioms tail_log
#print axioms square_log
#print axioms pay_log
#print axioms logUnit_absorb

end ZwsAudit.PrimeMark
end
