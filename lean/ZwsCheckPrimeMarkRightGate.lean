import ZwsCheckPrimeMarkCrowd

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

def midLevel (l : ℕ) := secondLevel l + l/2
def rightCut (n l : ℕ) := cut n (midLevel l)
def rightSize (n l : ℕ) := rightCut n l ^ capAt l
def quota (l : ℕ) := l/16

lemma shifted_spare (l : ℕ) : slots (primaryLevel l)*2^(secondLevel l+1) ≤ 2^(primaryLevel l) := by
  have h1 : 32*l+20+3 ≤ 32*(l+1) := by omega
  have h2 : l+1 ≤ 2^l := Nat.lt_two_pow_self
  have h3 : 32*2054 ≤ (2:ℕ)^19 := by decide
  have h4 : slots (primaryLevel l) ≤ 2^(l+19) := by
    calc
      _ ≤ 32*(l+1)*2054 := Nat.mul_le_mul_right 2054 h1
      _ = (l+1)*(32*2054) := by rw [mul_comm 32, mul_assoc]
      _ ≤ 2^l*2^19 := Nat.mul_le_mul h2 h3
      _ = _ := (pow_add (2:ℕ) l 19).symm
  refine (Nat.mul_le_mul_right (2^(secondLevel l+1)) h4).trans_eq ?_
  rw [← pow_add,show l+19+(secondLevel l+1) = primaryLevel l by unfold secondLevel primaryLevel; omega]

lemma mid_le (l : ℕ) : midLevel l ≤ primaryLevel l := by
  unfold midLevel primaryLevel secondLevel
  omega

lemma mid_ge (hl : 64 ≤ l) : 14 ≤ midLevel l := by
  unfold midLevel secondLevel
  omega

lemma cap_half (hl : 64 ≤ l) : capAt l ≤ 2^(l/2) := by
  have hh (t : ℕ) (ht : 32 ≤ t) : 65536*t+65536+t*1024 ≤ 2^t := by
    induction t,ht using Nat.le_induction with
    | base => decide
    | succ t ht ih => rw [pow_succ]; omega
  refine le_trans ?_ (hh (l/2) (by omega))
  unfold capAt depthAt primaryLevel
  omega

lemma right_fit (hl : 64 ≤ l) (hy : 1 ≤ rightCut n l) :
    rightSize n l ≤ cut n (secondLevel l) := by
  have ht : (rightSize n l)^(2^(secondLevel l)) ≤ n := by
    rw [rightSize,← pow_mul]
    refine (Nat.pow_le_pow_right hy ?_).trans (brackets n (midLevel l)).1
    rw [midLevel,pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (cap_half hl)
  by_contra! h
  exact (brackets n (secondLevel l)).2.not_ge ((Nat.pow_le_pow_left h _).trans ht)

lemma right_fits (hl : 64 ≤ l) (hy : 1 ≤ rightCut n l) :
    shortCut n l * rightSize n l * cut n (secondLevel l+1)^4 ≤ standard n := by
  have ht : cut n (secondLevel l+1)^2 ≤ cut n (secondLevel l) := by
    rw [Twins.cut,sq];exact Nat.sqrt_le _
  have hz : 1 ≤ cut n (secondLevel l) := hy.trans (cut_dec n (Nat.le_add_right ..))
  have hd : rightSize n l * cut n (secondLevel l+1)^4 ≤ cut n (secondLevel l)^4 := by
    rw [show cut n (secondLevel l+1)^4=(cut n (secondLevel l+1)^2)^2 by rw [← pow_mul]]
    exact (Nat.mul_le_mul (right_fit hl hy) (Nat.pow_le_pow_left ht _)).trans
      (by rw [← pow_succ'];exact Nat.pow_le_pow_right hz (by decide))
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ hd).trans (Nat.div_mul_le_self _ _)

#print axioms shifted_spare
#print axioms mid_le
#print axioms mid_ge
#print axioms cap_half
#print axioms right_fit
#print axioms right_fits

end ZwsAudit.PrimeMark
end
