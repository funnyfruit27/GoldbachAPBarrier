import ZwsCheckPrimeMarkNext
import ZwsCheckTwinsWeighted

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

def taxed (A : Finset ℕ) := ((16:ℝ)⁻¹)^A.card / (modulus A:ℝ)
def feePool (z n : ℕ) := ∑ A ∈ (later z n).powerset, taxed A

lemma taxed_nn (A : Finset ℕ) : 0 ≤ taxed A := by unfold taxed;positivity
lemma feePool_nn (z n : ℕ) : 0 ≤ feePool z n := sum_nonneg fun _ _ => taxed_nn _

lemma pricing (z n : ℕ) :
    feePool z n ≤ exp ((16:ℝ)⁻¹ * ∑ q ∈ later z n, (q:ℝ)⁻¹) := by
  have he : feePool z n = ∏ p ∈ later z n, (1+(16:ℝ)⁻¹/p) := by
    rw [prod_one_add]
    refine sum_congr rfl fun A _ => ?_
    rw [taxed,prod_div_distrib,prod_const,modulus,Nat.cast_prod]
  rw [he]
  refine (Real.prod_one_add_le_exp_sum (later z n)
    (f:=fun p : ℕ => (16:ℝ)⁻¹/p) (by intros;positivity)).trans_eq ?_
  simp only [div_eq_mul_inv,← mul_sum]

lemma fee_scale :
    ∃ C : ℝ, 0 < C ∧ ∀ {i n u : ℕ}, 4 ≤ cut n i → i+1 ≤ 8*u →
      (feePool (cut n i) n)^2 ≤ C*2^u := by
  obtain ⟨C,_,h⟩ := prime_price
  refine ⟨exp (C/8),exp_pos _,?_⟩
  intro i n u hz hu
  have hn := hz.trans (cut_below n i)
  have hx := log_pos (show (1:ℝ) < cut n i by exact_mod_cast (by omega : 1 < cut n i))
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast (by omega : 1 < n))
  have ht := (h hz (cut_below n i)).trans (add_le_add_right
    (Real.log_le_log (div_pos hl hx) ((log_ratio (by omega : 1 ≤ n) hz).trans
      (pow_le_pow_right₀ (by norm_num) hu))) C)
  rw [Real.log_pow] at ht
  push_cast at ht
  refine (pow_le_pow_left₀ (feePool_nn ..) (pricing (cut n i) n) 2).trans ?_
  rw [← Real.exp_nat_mul,← show exp ((u:ℝ)*log 2)=(2:ℝ)^u by
    rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)],← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith only [ht]

#print axioms taxed_nn
#print axioms feePool_nn
#print axioms pricing
#print axioms fee_scale

end ZwsAudit.PrimeMark
end
