import ZwsCheckStripInterval

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def loCut (Q R t z : ℕ) := max z (Q/(t*R))

def options (Q R t z : ℕ) := later (loCut Q R t z) (Q*R/t)

lemma inside (ht : 1 ≤ t) (hr : 1 ≤ R) :
    q ∈ options Q R t z ↔ q.Prime ∧ z < q ∧ Q < (t*q)*R ∧ t*q ≤ Q*R := by
  rw [options,in_later,loCut,max_lt_iff,Nat.div_lt_iff_lt_mul (Nat.mul_pos ht hr),
    Nat.le_div_iff_mul_le ht,← Nat.mul_assoc,Nat.mul_comm q t,and_assoc]

lemma options_bound (hz : 4 ≤ z) (ht : 1 ≤ t) (hr : 1 ≤ R) (Q : ℕ) :
    Q*R/t ≤ 2*loCut Q R t z*R^2 := by
  have hh : Q/(t*R) ≤ loCut Q R t z := le_max_right ..
  have hh1 : z ≤ loCut Q R t z := le_max_left ..
  have hh2 := (Nat.div_lt_iff_lt_mul (Nat.mul_pos ht hr)).mp
    (show Q/(t*R) < 2*loCut Q R t z by omega)
  have hu := Nat.mul_le_mul_right R hh2.le
  have hx := (Nat.div_mul_le_self (Q*R) t).trans hu
  apply Nat.le_of_mul_le_mul_right _ ht
  exact hx.trans_eq (by ring)

#print axioms inside
#print axioms options_bound

end ZwsAudit.Strip
end
