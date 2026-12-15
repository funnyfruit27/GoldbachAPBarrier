import ZwsCheckStripMain

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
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
open ZwsAudit.Strip
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma slot_step (i : ℕ) : slots (i+1) ≤ 2*slots i := by unfold slots; omega

lemma allocation (hk : 2*k+20 ≤ i) : slots i * 2^k ≤ 2^i := by
  have ha (l : ℕ) : slots (2*l+20) * 2^l ≤ 2^(2*l+20) := by
    induction l with
    | zero => decide
    | succ l ih =>
      have hg : slots ((2*l+20)+2) ≤ 2*slots (2*l+20) := by unfold slots;omega
      rw [show 2*(l+1)+20 = (2*l+20)+2 by omega,pow_add (2:ℕ) (2*l+20) 2,pow_succ _ l]
      exact (Nat.mul_le_mul_right _ hg).trans (by
        rw [show 2*slots (2*l+20)*(2^l*2) = slots (2*l+20)*2^l*2^2 by ring]
        exact Nat.mul_le_mul_right _ ih)
  induction i,hk using Nat.le_induction with
  | base => exact ha k
  | succ i _ ih =>
    rw [pow_succ']
    exact (Nat.mul_le_mul_right _ (slot_step i)).trans
      (by rw [mul_assoc];exact Nat.mul_le_mul_left 2 ih)

variable {A : Basket}

lemma packet_support (hn : 1 ≤ n) (hk : 2*k+20 ≤ i) (ha : FitsAt n i C A)
    (hV : V ∈ A) : modulus V ∈ Icc 1 (cut n k) := by
  have hp := mod_pos (fun q hq => prime_at _ q (ha.region.sub hV hq))
  have hx : modulus V ^ (2^k) ≤ n := by
    refine le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^i ≠ 0) (Nat.zero_le _) ?_
    rw [← pow_mul,mul_comm (2^k),pow_mul]
    have ht := Nat.pow_le_pow_left (ha.bound V hV) (2^k)
    rw [← pow_mul n] at ht
    exact ht.trans (Nat.pow_le_pow_right hn (allocation hk))
  refine mem_Icc.mpr ⟨hp,?_⟩
  exact Nat.le_of_lt_succ (lt_of_not_ge fun h =>
    (brackets n k).2.not_ge ((Nat.pow_le_pow_left h _).trans hx))

lemma packet_count (hn : 1 ≤ n) (hk : 2*k+20 ≤ i) (ha : FitsAt n i C A) :
    A.card ≤ cut n k := by
  have hh (S) (hs : S ∈ A) : ∀ q ∈ S, Nat.Prime q :=
    fun q hq => prime_at _ q (ha.region.sub hs hq)
  have hu : A.card ≤ (Icc 1 (cut n k)).card := by
    refine card_le_card_of_injOn modulus (fun S hs => packet_support hn hk ha hs) ?_
    exact fun S hs T ht he => mod_inj (hh S hs) (hh T ht) he
  rw [Nat.card_Icc] at hu
  omega

#print axioms allocation
#print axioms packet_support
#print axioms packet_count

end ZwsAudit.Sweep
end
