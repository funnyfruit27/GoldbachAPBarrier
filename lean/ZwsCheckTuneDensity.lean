import ZwsCheckTuneBlock
import ZwsCheckHingeRepeated

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Tune
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def bad (n : ℕ) := (Icc 1 n).filter fun q => ¬Squarefree q

def mults (n d : ℕ) := (range n.succ).filter fun q => q ≠ 0 ∧ d ∣ q

lemma mults_size (n d : ℕ) : ((mults n d).card:ℝ) ≤ (n:ℝ)/d := by
  rw [mults,Nat.card_multiples']
  exact Nat.cast_div_le

lemma bad_size (hn : 2 ≤ n) : ((bad n).card:ℝ) ≤ (3/4) * n := by
  let D (d : ℕ) := mults n ((d+1)^2)
  have hh : bad n ⊆ mults n 4 ∪ (Ico 2 n).biUnion D := by
    intro m hm
    obtain ⟨ht,h1⟩ := mem_filter.mp hm
    obtain ⟨ha,hb⟩ := mem_Icc.mp ht
    rw [Nat.squarefree_iff_prime_squarefree] at h1
    push Not at h1
    obtain ⟨p,hp,hd⟩ := h1
    have hx := (Nat.le_of_dvd (by omega : 0 < m) (dvd_of_mul_left_dvd hd)).trans hb
    have hu := hp.two_le
    rw [mem_union]
    by_cases he : p = 2
    · left
      rw [he] at hd
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hd⟩
    right
    refine mem_biUnion.mpr ⟨p-1,mem_Ico.mpr ⟨by omega,by omega⟩,
      mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,?_⟩⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ p),pow_two]
  have h := (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_add,Nat.cast_sum] at h'
  refine h'.trans ((add_le_add (mults_size n 4)
    (sum_le_sum fun d _ => mults_size n ((d+1)^2))).trans ?_)
  simp only [Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have ht := Hinge.squares_tail (by decide : 1 ≤ 2) hn
  norm_num at ht
  linarith only [ht]

def shellSet (Q : ℕ) := Icc 1 (8*Q) \ Icc 1 Q
def good (Q : ℕ) := shellSet Q \ bad (8*Q)

theorem good_size (hq : 1 ≤ Q) : (Q:ℝ) ≤ (good Q).card := by
  have he : Icc 1 Q ⊆ Icc 1 (8*Q) := Icc_subset_Icc le_rfl (by omega)
  have h1 : (shellSet Q).card = 7 * Q := by
    rw [shellSet,card_sdiff_of_subset he,Nat.card_Icc,Nat.card_Icc]
    omega
  have h2 := bad_size (by omega : 2 ≤ 8*Q)
  have hp : (bad (8*Q)).card ≤ 6 * Q := by
    suffices ((bad (8*Q)).card:ℝ) ≤ 6 * Q by exact_mod_cast this
    push_cast at h2
    linarith
  have ht := le_card_sdiff (bad (8*Q)) (shellSet Q)
  unfold good
  exact_mod_cast (show Q ≤ (shellSet Q \ bad (8*Q)).card by omega)

#print axioms bad_size
#print axioms good_size

end ZwsAudit.Tune
end
