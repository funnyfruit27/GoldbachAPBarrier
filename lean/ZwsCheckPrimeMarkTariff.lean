import ZwsCheckPrimeMarkGate
import ZwsCheckPrimeMarkJointDiff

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

def boost (l : ℕ) : ℝ := 2^(20*l+6)
def jointPrice (Y K : ℕ) (f : Reader) (v : ℕ × ℕ) :=
  if lives Y K v.1 ∧ lives Y K v.2 then jointDiff f v.1.primeFactors v.2.primeFactors else 0

lemma boost_pos (l : ℕ) : 0 < boost l := by unfold boost; positivity

lemma inflation (hn : n ≤ capAt l + capAt l) :
    (1+1/65536:ℝ)^n ≤ 2^(4*(l+1)) := by
  have hx : n ≤ 65536*(2*(l+1)) := by unfold capAt depthAt primaryLevel at hn; omega
  have hy : (n:ℝ) ≤ 65536*↑(2*(l+1):ℕ) := by exact_mod_cast hx
  have hz : (n:ℝ)*(1/65536) ≤ ↑(2*(l+1):ℕ)*1 := by linarith only [hy]
  have hu : 1+1/65536 ≤ exp (1/65536) := by rw [add_comm];exact add_one_le_exp _
  refine (pow_le_pow_left₀ (by norm_num) hu n).trans ?_
  rw [← exp_nat_mul]
  refine (Real.exp_le_exp.mpr hz).trans ?_
  rw [exp_nat_mul,show 4*(l+1)=2*(2*(l+1)) by omega,pow_mul (2:ℝ)]
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [Real.exp_one_lt_d9] : exp 1 ≤ 2^2) _

lemma price_bound {f : Reader} (hf : rated f) (hb : h+k ≤ l) (Y : ℕ) (v : ℕ × ℕ) :
    |jointPrice Y (capAt l) (readFew h k f) v| ≤ boost l := by
  unfold jointPrice
  split
  · rename_i hu
    have ht := inflation (Nat.add_le_add hu.1.2 hu.2.2)
    refine (joint_bound hf (by norm_num : (1:ℝ) ≤ 65536) h k _ _).trans ?_
    have hs := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 65536) hb
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4))
      ht (by positivity) (by positivity)).trans_eq ?_
    rw [show (4:ℝ)=2^2 by norm_num,show (65536:ℝ)=2^16 by norm_num,← pow_mul,
      ← pow_add,← pow_add,boost]
    congr 1
    omega
  rw [abs_zero]
  exact (boost_pos _).le

#print axioms boost_pos
#print axioms inflation
#print axioms price_bound

end ZwsAudit.PrimeMark
end
