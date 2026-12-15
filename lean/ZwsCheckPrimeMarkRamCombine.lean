import ZwsCheckPrimeMarkRamPeel
import ZwsCheckPrimeMarkRamCross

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

variable {ι κ : Type} {P : DivForm ι} {R : DivForm κ}

def lossLevel (s : ℕ) := 2^s + 2^s
def ramAggregate (n s : ℕ) := 3 * ramPrice n ^ 2 *
  ((1 + 2^s * (4 * envelope n)) * envelope n ^ lossLevel s)

lemma dilution : ∀ᶠ n : ℕ in atTop, dilation n ≤ tunedCut n ∧ (tunedCut n:ℝ) ≤ n := by
  filter_upwards [test_exists 1 0] with n hh
  exact ⟨(pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by omega : sweepDepth n ≤ 6*sweepDepth n)).trans (by exact_mod_cast hh.2.2),
    Nat.cast_le.mpr (cut_below n _)⟩

theorem combine_trunc (hp : Prepared n P) (hr : Prepared n R) (hn : 1 ≤ n)
    (hz : dilation n ≤ tunedCut n) :
    dilation n * |P.dual R n - truncSigma n n * (P.avg * R.avg)| ≤ ramAggregate n 13 := by
  have h0 : dilation n ≤ n := hz.trans (Nat.cast_le.mpr (cut_below n _))
  rw [DivForm.diagonal hp.length,DivForm.biprod,truncSigma,sum_mul,← sum_sub_distrib]
  have hh := (abs_sum_le_sum_abs ..).trans
    (sum_le_sum (fun q (hq : q ∈ Icc 1 n) => ram_cross hp hr hn h0 (mem_Icc.mp hq).1))
  rw [← mul_sum] at hh
  refine (mul_le_mul_of_nonneg_left hh (dilation_pos n).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (combined_weight hn hz 13) (by positivity)

lemma ram_env_compare (hn : 1 ≤ n) (hl : 1 ≤ log n) : ramEnv n ≤ 2*logScale * log n := by
  rw [mul_assoc]
  exact (env_squared hn).trans (mul_le_mul_of_nonneg_left (env_compare hl) (by norm_num))

def majorFactor (s : ℕ) := 3 * (8*(2*logScale)^25)^2 *
    ((1+2^s*(4*logScale))*logScale^lossLevel s)

lemma major_bound (hn : 1 ≤ n) (hl : 1 ≤ log n) (s : ℕ) :
    ramAggregate n s ≤ majorFactor s * log n ^ (51 + lossLevel s) := by
  have h1 : 0 ≤ log n := log_nn n
  have h2 := logScale_pos
  have hr := ram_price_nn n
  have he := env_nn n
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans (ram_one n)) (ram_env_compare hn hl) 25) (by norm_num : (0:ℝ) ≤ 8)
  have h3 : 1 + 2^s * (4 * envelope n) ≤ (1+2^s*(4*logScale))*log n := by
    have ht := mul_le_mul_of_nonneg_left (env_compare hl) (by positivity : 0 ≤ (2:ℝ)^s*4)
    rw [add_mul,one_mul]
    exact add_le_add hl (by linarith only [ht])
  have h4 := mul_le_mul h3 (pow_le_pow_left₀ he (env_compare hl) (lossLevel s))
    (by positivity) (by positivity)
  have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hm 2) (by norm_num : (0:ℝ) ≤ 3)
  refine (mul_le_mul h5 h4 (by positivity) (by positivity)).trans_eq ?_
  rw [majorFactor,pow_add,mul_pow,mul_pow]
  ring

lemma log_dilution (k A : ℕ) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * log n ^ k ≤ dilation n * (ε / log n ^ A) := by
  filter_upwards [huge_scale (k+A+1),logNatTop.eventually (eventually_ge_atTop (C/ε)),
    logNatTop.eventually (eventually_gt_atTop 0)] with n hh hv hl
  have hu : C ≤ log n*ε := (div_le_iff₀ he).mp hv
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < log n ^ A)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh.1 he.le)
  rw [pow_succ,pow_add]
  linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ log n ^ k * log n ^ A)]

#print axioms dilution
#print axioms combine_trunc
#print axioms ram_env_compare
#print axioms major_bound
#print axioms log_dilution

end ZwsAudit.PrimeMark
end
