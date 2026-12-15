import ZwsCheckPrimeMarkGridPrime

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

def gridRank (Q : ℕ) := ∑ d ∈ Ioc 0 Q, d.totient

def gridHalf (Q : ℕ) :=
  (Ioc 0 Q).biUnion fun d => ((range d).filter (fun a => d.Coprime a)).image fun a => (d,a)

def gridBad (Q : ℕ) :=
  (Nat.primesLE Q).biUnion fun p =>
    ((Ioc 0 Q).filter (fun x => p ∣ x)) ×ˢ ((Ioc 0 Q).filter (fun x => p ∣ x))

lemma grid_half_card (Q : ℕ) : (gridHalf Q).card ≤ gridRank Q := by
  apply card_biUnion_le.trans
  exact sum_le_sum fun d _ => (card_image_le.trans (Nat.totient_eq_card_coprime d).symm.le)

lemma grid_bad_card (Q : ℕ) : 72*(gridBad Q).card ≤ 35*Q^2 := by
  apply le_trans _ (prime_square_sum Q)
  refine Nat.mul_le_mul_left _ (card_biUnion_le.trans (sum_le_sum fun p _ => ?_))
  rw [card_product,Nat.Ioc_filter_dvd_card_eq_div,sq]

lemma grid_cover (Q : ℕ) :
    (Ioc 0 Q) ×ˢ (Ioc 0 Q) ⊆
      ((gridHalf Q ∪ (gridHalf Q).image Prod.swap) ∪ (Ioc 0 Q).image (fun d => (d,d))) ∪
        gridBad Q := by
  rintro ⟨a,b⟩ hab
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  rw [mem_union,mem_union,mem_union]
  by_cases hc : a.Coprime b
  · left
    rcases lt_trichotomy a b with h|h|h
    · exact Or.inl (Or.inr (mem_image.mpr ⟨(b,a),mem_biUnion.mpr ⟨b,hb,mem_image.mpr
        ⟨a,mem_filter.mpr ⟨mem_range.mpr h,hc.symm⟩,rfl⟩⟩,rfl⟩))
    · subst b
      exact Or.inr (mem_image.mpr ⟨a,ha,rfl⟩)
    · exact Or.inl (Or.inl (mem_biUnion.mpr ⟨a,ha,mem_image.mpr
        ⟨b,mem_filter.mpr ⟨mem_range.mpr h,hc⟩,rfl⟩⟩))
  obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hx := mem_Ioc.mp ha
  exact Or.inr (mem_biUnion.mpr ⟨p,Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_dvd hx.1 h1).trans hx.2,hp⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨ha,h1⟩,mem_filter.mpr ⟨hb,h2⟩⟩⟩)

theorem grid_rank_lower (Q : ℕ) : 37*Q^2 ≤ 144*gridRank Q+72*Q := by
  have h0 := (card_le_card (grid_cover Q)).trans (card_union_le _ _)
  have h1 := card_union_le (gridHalf Q ∪ (gridHalf Q).image Prod.swap)
    ((Ioc 0 Q).image fun d => (d,d))
  have h2 := card_union_le (gridHalf Q) ((gridHalf Q).image Prod.swap)
  have h3 : ((gridHalf Q).image Prod.swap).card ≤ gridRank Q :=
    card_image_le.trans (grid_half_card Q)
  have h4 : ((Ioc 0 Q).image fun d => (d,d)).card ≤ Q :=
    card_image_le.trans (by simp)
  rw [card_product,Nat.card_Ioc,Nat.sub_zero,← sq] at h0
  have h5 := grid_bad_card Q
  have h6 := grid_half_card Q
  omega

#print axioms grid_half_card
#print axioms grid_bad_card
#print axioms grid_cover
#print axioms grid_rank_lower

end ZwsAudit.PrimeMark
end
