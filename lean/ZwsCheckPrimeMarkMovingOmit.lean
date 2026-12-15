import ZwsCheckPrimeMarkMovingTests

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

def testSquare (n y h : ℕ) := 2 * ((n:ℝ)/y) * (factorFee * log n ^ 2 * (16:ℝ)^h)
lemma test_square_price  (hL : 1 ≤ log n) (hn : 2 ≤ n) (ev : Even n)
    (hp : log n^(A+1026) ≤ (2:ℝ)^h) (hy : 2^(6*h) ≤ y) :
    testSquare n y h ≤ 2*factorFee * logUnit n A := by
  have hx : (n:ℝ) ≤ capacityAt n :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (sigma_ge hn ev)
  have hv := zero_lt_one.trans_le hL
  have hw : (16:ℝ)^h * 2^h ≤ y := by
    have he : (16:ℝ)^h * 2^h = 2^(5*h) := by rw [pow_mul,← mul_pow];norm_num
    rw [he]
    exact (pow_le_pow_right₀ (by norm_num) (by omega : 5*h ≤ 6*h)).trans
      (by exact_mod_cast hy)
  have hy' : 0 < (y:ℝ) := lt_of_lt_of_le (by positivity) hw
  have hu : log n^2 * log n^A * (16:ℝ)^h ≤ y := by
    rw [← pow_add,mul_comm]
    exact (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hL
      (by omega : 2+A ≤ A+1026)).trans hp) (by positivity : 0 ≤ (16:ℝ)^h)).trans hw
  have hf := fee_nonneg
  rw [testSquare,logUnit,← mul_div_assoc,div_mul_eq_mul_div,← mul_div_assoc,
    div_le_div_iff₀ hy' (by positivity)]
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul hx hu (by positivity) (capacity_nonneg hn ev))
    (by positivity : 0 ≤ 2*factorFee)
  linarith only [hm]


lemma test_omit (hn : 4096 ≤ n) (hl : 1 ≤ log n) (hy : 4 ≤ cut n i)
    (hw : Piece n a b) (h : ℕ) {F : Finset (ℕ × ℕ)} {w : ℕ × ℕ → ℝ}
    (hf : Allowed n i k F) (hd : disk F w) :
    |signedTest F w n (lowPeak n (cut n i) h a b) -
      signedTest F w n (cleanCore n (cut n i) h a b)| ≤ testSquare n (cut n i) h := by
  have hv := fee_nonneg
  have hh : cleanCore n (cut n i) h a b ⊆ lowPeak n (cut n i) h a b := filter_subset ..
  refine (remove_test hh F w n).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (moving_dropped hn (by omega : 1 ≤ cut n i) (cut_below n i) hw h)
    (by positivity : 0 ≤ factorFee * log n ^ 2 * (16:ℝ)^h))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  have hb := (Finset.mem_sdiff.mp hp).1
  obtain ⟨ha,_,ht,_,_,_,_,hc⟩ := check_low hn hw hb
  have he := (point_cost hn hl (by omega : 0 < p) ht.le).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
      ((le_max_left _ _).trans hc)) (by positivity))
  rw [abs_mul]
  refine (mul_le_mul (signed_point hf hd hb) he (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show (16:ℝ) = 4*4 by norm_num,mul_pow]
  ring

lemma basic_cost (A k : ℕ) : ∀ᶠ n : ℕ in atTop,
    Even n → 8*(n:ℝ)/cut n k ≤ logUnit n A := by
  filter_upwards [cut_large k A 8,logNatTop.eventually (eventually_gt_atTop 0),eventually_ge_atTop 2]
    with n hs hl hn ev
  have hh : 0 < (cut n k:ℝ) := lt_of_lt_of_le (by positivity) hs
  refine le_trans ?_ (pay_log hn ev A)
  rw [allowance,div_le_div_iff₀ hh (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)]

#print axioms test_square_price
#print axioms test_omit
#print axioms basic_cost

end ZwsAudit.PrimeMark
end
