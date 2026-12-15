import ZwsCheckPrimeMarkMovingTransfer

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

theorem check_low (hn : 4096 ≤ n) (hw : Piece n a b) (hp : p ∈ lowPeak n y h a b) :
    1 < p ∧ 1 < n-p ∧ p < n ∧ ¬p.Prime ∧ ¬(n-p).Prime ∧
    beyond (y) p ∧ beyond (y) (n-p) ∧ peak n p ≤ h := by
  obtain ⟨ha,hh⟩ := mem_filter.mp hp
  obtain ⟨hb,hc⟩ := mem_filter.mp ha
  obtain ⟨hd,hf,hg⟩ := mem_filter.mp hb
  have hl := hw.left
  have hr := hw.right
  have hv := mem_Ioc.mp hd
  unfold Coupled.start at hl
  unfold Coupled.stop at hr
  exact ⟨by omega,by omega,hc.2.1,hf,hg,hc.2.2.1,hc.2.2.2,hh⟩

theorem moving_discard (hn : 4096 ≤ n) (hz : 1 ≤ y) (hu : y ≤ n) (hw : Piece n a b) (h : ℕ) :
    ((lowPeak n y h a b).card:ℝ) ≤ (cleanCore n y h a b).card + 2 * ((n:ℝ)/y) := by
  let A := (lowPeak n y h a b).filter fun p => ¬Squarefree (n-p)
  let B := (lowPeak n y h a b).filter fun p => ¬Squarefree p
  have h1 : lowPeak n y h a b ⊆ cleanCore n y h a b ∪ (A ∪ B) := by
    intro p hp
    simp only [cleanCore,A,B,mem_union,mem_filter,hp,true_and]
    tauto
  have hx : (lowPeak n y h a b).card ≤ (cleanCore n y h a b).card + (A.card + B.card) :=
    (card_le_card h1).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  have hA : (A.card:ℝ) ≤ (n:ℝ) / y := by
    refine Center.count_square (fun p hp => (check_low hn hw (mem_filter.mp hp).1).2.2.1) hz hu ?_
    intro p hp
    obtain ⟨hh,ht⟩ := mem_filter.mp hp
    obtain ⟨_,h2,_,_,_,_,hb,_⟩ := check_low hn hw hh
    exact ⟨rough_min h2 hb,ht⟩
  have hB : (B.card:ℝ) ≤ (n:ℝ) / y := by
    have h3 (p) (hp : p ∈ B) := check_low hn hw (mem_filter.mp hp).1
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

lemma moving_dropped (hn : 4096 ≤ n) (hz : 1 ≤ y) (hu : y ≤ n) (hw : Piece n a b) (h : ℕ) :
    (((lowPeak n y h a b \ cleanCore n y h a b).card):ℝ) ≤ 2 * ((n:ℝ) / y) := by
  have he := moving_discard hn hz hu hw h
  have hs : cleanCore n y h a b ⊆ lowPeak n y h a b := filter_subset ..
  rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  linarith only [he]

def squareCost (n y h : ℕ) := 2 * ((n:ℝ)/y) * (factorFee * log n ^ 2 * (4:ℝ)^h)

lemma square_omit (hn : 4096 ≤ n) (hl : 1 ≤ log n) (hz : 1 ≤ y)
    (hu : y ≤ n) (hw : Piece n a b) (h : ℕ) :
    |Twins.total n (lowPeak n y h a b) - Twins.total n (cleanCore n y h a b)| ≤
      squareCost n y h := by
  have hv := fee_nonneg
  refine (shave (show cleanCore n y h a b ⊆ lowPeak n y h a b from filter_subset ..) n).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (moving_dropped hn hz hu hw h)
    (by positivity : 0 ≤ factorFee * log n ^ 2 * (4:ℝ)^h))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨ha,_,hb,_,_,_,_,hc⟩ := check_low hn hw (Finset.mem_sdiff.mp hp).1
  refine (point_cost hn hl (by omega : 0 < p) hb.le).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    ((le_max_left _ _).trans hc)) (by positivity)

#print axioms check_low
#print axioms moving_discard
#print axioms moving_dropped
#print axioms square_omit

end ZwsAudit.PrimeMark
end
