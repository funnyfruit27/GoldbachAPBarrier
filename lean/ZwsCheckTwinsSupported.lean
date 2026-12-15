import ZwsCheckTwinsBuild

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

theorem build (hn : 4096 ≤ n) (hl : 1 ≤ log n) (ev : Even n) (hc : Controlled C)
    (h0 : 0 ≤ C) (hi : 4 ≤ i) : ∃ A, FitsAt n i C A := by
  suffices ht : ∀ w i, 4 ≤ i → cut n i ≤ w → ∃ A, FitsAt n i C A from ht _ i hi le_rfl
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro i hi hw
    by_cases he : cut n (i+1) < 4
    · exact ⟨_,final_basket (by omega) ev h0 he⟩
    have hs : cut n (i+1) ^ 2 ≤ cut n i := by rw [cut,sq];exact Nat.sqrt_le _
    have hl' : cut n (i+1) < w := by nlinarith
    obtain ⟨A,hA⟩ := ih _ hl' (i+1) (by omega) le_rfl
    exact ⟨_,add_basket hn hl ev hc hi (le_of_not_gt he) hA⟩

lemma slot_small (hi : 20 ≤ i) : slots i * 8 ≤ 2^i := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
    rw [mul_right_comm (slots i) 8 2]
    apply Nat.mul_le_mul_right
    unfold slots
    rw [mul_right_comm (i+3) 2054 2]
    exact Nat.mul_le_mul_right _ (by omega)

lemma eighth (hn : 4096 ≤ n) (hp : p^8 ≤ n) : p ≤ Nat.sqrt (standard n) := by
  rw [Nat.le_sqrt,standard_floor]
  refine Nat.le_floor ?_
  rw [Nat.cast_mul,← sq]
  have ha := fourth_ge hn
  refine le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by linarith : 0 ≤ fourth n) ?_
  rw [fourth_four,← pow_mul]
  exact_mod_cast hp

lemma support {A : Basket} (hn : 4096 ≤ n) (hi : 20 ≤ i) (ha : FitsAt n i C A)
    (hV : V ∈ A) :
    modulus V ∈ Icc 1 (Nat.sqrt (standard n)) := by
  have hp := mod_pos (fun q hq => prime_at _ q (ha.region.sub hV hq))
  refine mem_Icc.mpr ⟨hp,eighth hn ?_⟩
  refine le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^i ≠ 0) (Nat.zero_le _) ?_
  rw [← pow_mul,mul_comm 8,pow_mul]
  exact (Nat.pow_le_pow_left (ha.bound V hV) 8).trans
    (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (slot_small hi))

#print axioms build
#print axioms slot_small
#print axioms eighth
#print axioms support

end ZwsAudit.Twins
end
