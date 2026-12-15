import ZwsCheckProductBoxMain

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def inner (l : ℕ) := 2*l
def outer (l : ℕ) := 3*l+20

lemma spare (l : ℕ) : slots (outer l) * 2^(inner l) ≤ 2^(outer l) := by
  have hs : slots (3*l+20) ≤ 2^(l+20) := by
    induction l with
    | zero => decide
    | succ l ih =>
      rw [show l+1+20=l+20+1 by omega,pow_succ]
      refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
      unfold slots
      omega
  unfold inner outer
  rw [show 2^(3*l+20) = (2:ℕ)^(l+20)*2^(2*l) by rw [← pow_add];congr 1;omega]
  exact Nat.mul_le_mul_right _ hs

variable {A : Basket}


lemma fits_support (hn : 1 ≤ n) (hk : slots i * 2^k ≤ 2^i) (ha : FitsAt n i C A)
    (hV : V ∈ A) : modulus V ∈ Icc 1 (cut n k) := by
  have hp := mod_pos (fun q hq => prime_at _ q (ha.region.sub hV hq))
  have hx : modulus V ^ (2^k) ≤ n := by
    refine le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^i ≠ 0) (Nat.zero_le _) ?_
    rw [← pow_mul,mul_comm (2^k),pow_mul]
    have ht := Nat.pow_le_pow_left (ha.bound V hV) (2^k)
    rw [← pow_mul n] at ht
    exact ht.trans (Nat.pow_le_pow_right hn hk)
  refine mem_Icc.mpr ⟨hp,?_⟩
  exact Nat.le_of_lt_succ (lt_of_not_ge fun h =>
    (brackets n k).2.not_ge ((Nat.pow_le_pow_left h _).trans hx))

lemma fits_count (hn : 1 ≤ n) (hk : slots i * 2^k ≤ 2^i) (ha : FitsAt n i C A) :
    A.card ≤ cut n k := by
  have hh (S) (hs : S ∈ A) : ∀ q ∈ S, Nat.Prime q :=
    fun q hq => prime_at _ q (ha.region.sub hs hq)
  have hu : A.card ≤ (Icc 1 (cut n k)).card := by
    refine card_le_card_of_injOn modulus (fun S hs => fits_support hn hk ha hs) ?_
    exact fun S hs T ht he => mod_inj (hh S hs) (hh T ht) he
  rw [Nat.card_Icc] at hu
  omega

#print axioms spare
#print axioms fits_support
#print axioms fits_count

end ZwsAudit.PrimeMark
end
