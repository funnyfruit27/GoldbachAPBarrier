import ZwsCheckTwinsSupported

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket}

def matrix (n a b Q : ℕ) (S T : Finset ℕ) :=
  parity S * parity T * bothAt n a b Q (modulus S) (modulus T)

def approximationAt (n a b Q : ℕ) (A : Basket) :=
  ∑ p ∈ arena n a b, baseValue n Q p * duplex n p (packet A)

lemma corners (n a b Q : ℕ) (A : Basket) :
    approximationAt n a b Q A = ∑ S ∈ A, ∑ T ∈ A, matrix n a b Q S T := by
  conv_rhs => rw [sum_comm]
  simp only [approximationAt,matrix,duplex,packet,bothAt,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun T _ => sum_congr rfl fun p _ => by ring

lemma main_entry (n a b Q : ℕ) : matrix n a b Q ∅ ∅ = bothAt n a b Q 1 1 := by
  simp [matrix,parity,modulus]

theorem off_main (h0 : ∅ ∈ A) (n a b Q : ℕ) :
    approximationAt n a b Q A - bothAt n a b Q 1 1 =
      ((∑ T ∈ A.erase ∅, matrix n a b Q ∅ T) + (∑ S ∈ A.erase ∅, matrix n a b Q S ∅)) +
      ∑ S ∈ A.erase ∅, ∑ T ∈ A.erase ∅, matrix n a b Q S T := by
  have hh (S : Finset ℕ) :
      ∑ T ∈ A, matrix n a b Q S T = matrix n a b Q S ∅ + ∑ T ∈ A.erase ∅, matrix n a b Q S T :=
    (add_sum_erase _ _ h0).symm
  rw [corners,← add_sum_erase A (fun S => ∑ T ∈ A, matrix n a b Q S T) h0]
  simp_rw [hh]
  rw [sum_add_distrib,main_entry]
  ring

lemma matrix_abs (n a b Q : ℕ) (S T : Finset ℕ) :
    |matrix n a b Q S T| = |bothAt n a b Q (modulus S) (modulus T)| := by
  simp only [matrix,parity,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

#print axioms corners
#print axioms off_main
#print axioms matrix_abs

end ZwsAudit.Twins
end
