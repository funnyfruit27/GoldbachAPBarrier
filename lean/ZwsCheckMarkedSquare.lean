import ZwsCheckMarkedProlific

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def distinct (n : ℕ) :=
  (suspects n).filter fun p => Squarefree p ∧ Squarefree (n-p)

theorem repeated (hn : 4096 ≤ n) (hz : 1 ≤ rangeLimit n 3) (hu : rangeLimit n 3 ≤ n) :
    ((suspects n).card:ℝ) ≤ (distinct n).card + 2 * ((n:ℝ)/rangeLimit n 3) := by
  let A := (suspects n).filter fun p => ¬Squarefree (n-p)
  let B := (suspects n).filter fun p => ¬Squarefree p
  have h1 : suspects n ⊆ distinct n ∪ (A ∪ B) := by
    intro p hp
    simp only [distinct,A,B,mem_union,mem_filter,hp,true_and]
    tauto
  have hx : (suspects n).card ≤ (distinct n).card + (A.card + B.card) :=
    (card_le_card h1).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  have hA : (A.card:ℝ) ≤ (n:ℝ) / rangeLimit n 3 := by
    refine Center.count_square (fun p hp => (check_suspect hn (mem_filter.mp hp).1).2.2.1) hz hu ?_
    intro p hp
    obtain ⟨hh,ht⟩ := mem_filter.mp hp
    obtain ⟨_,h2,_,_,_,_,hb,_⟩ := check_suspect hn hh
    exact ⟨rough_min h2 hb,ht⟩
  have hB : (B.card:ℝ) ≤ (n:ℝ) / rangeLimit n 3 := by
    have h3 (p) (hp : p ∈ B) := check_suspect hn (mem_filter.mp hp).1
    have hi : Set.InjOn (fun p : ℕ => n-p) B := by
      intro p hp q hq he
      change n-p = n-q at he
      have := (h3 p hp).2.2.1
      have := (h3 q hq).2.2.1
      omega
    rw [← card_image_of_injOn hi]
    refine Center.count_square ?_ hz hu ?_
    · intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      have := (h3 p hp).1
      omega
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hu,_,ht,_,_,hh,_⟩ := h3 p hp
    rw [Nat.sub_sub_self ht.le]
    exact ⟨rough_min hu hh,(mem_filter.mp hp).2⟩
  have hv := (Nat.cast_le (α:=ℝ)).mpr hx
  push_cast at hv
  linarith only [hA,hB,hv]

#print axioms repeated

end ZwsAudit.Marked
end
