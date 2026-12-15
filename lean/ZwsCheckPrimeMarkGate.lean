import ZwsCheckPrimeMarkSmallWords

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

def capAt (l : ℕ) := depthAt (primaryLevel l)
def gateAt (l : ℕ) := Nat.clog 2 (16*capAt l)
def baseCut (n l : ℕ) := cut n (gateAt l)
def labelCap (n l : ℕ) := baseCut n l ^ capAt l

lemma depth_ge (l : ℕ) : 2 ≤ capAt l := by unfold capAt depthAt; omega

lemma gate_lower (l : ℕ) : 16*capAt l ≤ 2^gateAt l := Nat.le_pow_clog (by decide) _

lemma gate_ge (l : ℕ) : 6 ≤ gateAt l := by
  by_contra! ht
  have hx := (gate_lower l).trans (Nat.pow_le_pow_right (by decide) (by omega : gateAt l ≤ 5))
  unfold capAt depthAt at hx
  norm_num at hx
  omega

lemma gate_double {t d : ℕ} (ht : 1 ≤ t) (hd : 2^(t-1) < 16*d) : 2^t < 32*d := by
  have hp := Nat.mul_lt_mul_of_pos_right hd (by decide : 0 < 2)
  rw [← pow_succ, Nat.sub_add_cancel ht,Nat.mul_right_comm 16] at hp
  exact hp

lemma gate_upper (l : ℕ) : 2^gateAt l < 32*capAt l := by
  have ht : 1 ≤ gateAt l := le_trans (by decide : 1 ≤ 6) (gate_ge l)
  exact gate_double ht (Nat.pow_lt_of_lt_clog
    (Nat.sub_lt ht (by decide : (0:ℕ) < 1) : gateAt l - 1 < Nat.clog 2 (16*capAt l)))

lemma gate_le (hl : 32 ≤ l) : gateAt l ≤ l := by
  apply Nat.clog_le_of_le_pow
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ]
    have ha : capAt (l+1) ≤ capAt l * 2 := by
      unfold capAt depthAt
      rw [Nat.mul_right_comm (primaryLevel l+2)]
      exact Nat.mul_le_mul_right _ (by unfold primaryLevel; omega)
    refine (Nat.mul_le_mul_left 16 ha).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ih

lemma gate_fits (hl : 32 ≤ l) (hz : 1 ≤ baseCut n l) :
    labelCap n l * labelCap n l * cut n (secondLevel l)^4 ≤ standard n := by
  have hk : gateAt l ≤ secondLevel l := (gate_le hl).trans (by unfold secondLevel;omega)
  have ht : (capAt l + capAt l + 4)*4 ≤ 2^gateAt l :=
    le_trans (by have := depth_ge l;omega) (gate_lower l)
  have he : (baseCut n l ^ (capAt l + capAt l + 4))^4 ≤ n := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hz ht).trans (brackets n (gateAt l)).1
  have hh : baseCut n l ^ (capAt l + capAt l + 4) ≤ standard n := by
    by_contra! hh
    rw [std_cut] at hh
    exact (brackets n 2).2.not_ge ((Nat.pow_le_pow_left hh 4).trans he)
  rw [pow_add,pow_add] at hh
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cut_dec n hk) 4)) hh

#print axioms depth_ge
#print axioms gate_lower
#print axioms gate_ge
#print axioms gate_double
#print axioms gate_upper
#print axioms gate_le
#print axioms gate_fits

end ZwsAudit.PrimeMark
end
