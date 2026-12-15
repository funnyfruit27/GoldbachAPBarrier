import ZwsCheckPrimeMarkCultivar
import ZwsCheckPrimeMarkReap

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

def orchard (n i j : ℕ) := harvest n i ∩ kept n i j (start n) (stop n)

lemma trim_harvest (hy : 65536 ≤ cut n 6) (hi : 6 ≤ i) (hj : 6 ≤ j)
    (hz : 1 ≤ cut n j) (hp : p ∈ harvest n i)
    (he : p ∉ kept n i j (start n) (stop n)) :
    Twins.both n (cut n 6) p ∨ depthAt i < peak n p ∨
      p ∈ modest n i (start n) (stop n) \ refined n i (start n) (stop n) := by
  obtain ⟨hm,hc,hb,hx,_,hs⟩ := harvest_info hy hi hj hz hp
  by_cases hp' : Nat.Prime (n-p)
  · left
    refine ⟨hb.1,hb.2.1,hx,?_⟩
    intro r hr hd
    rw [(Nat.prime_dvd_prime_iff_eq hr hp').mp hd]
    have hu := (mem_Ioc.mp hm).2
    unfold stop at hu
    have h1 : 4 * cut n 6 ≤ n := by
      refine le_trans ?_ (brackets n 6).1
      refine (Nat.mul_le_mul_right _ (le_trans (by decide : 4 ≤ 65536) hy)).trans ?_
      rw [← sq]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    omega
  right
  by_cases h1 : depthAt i < peak n p
  · exact Or.inl h1
  right
  have h2 : p ∈ arena n (start n) (stop n) := mem_filter.mpr ⟨hm,hc,hp'⟩
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨h2,hb⟩,le_of_not_gt h1⟩,
    fun ht => he (mem_filter.mpr ⟨ht,hs⟩)⟩

lemma prune :
    ∃ C : ℝ, 0 < C ∧ ∀ {i j : ℕ}, 6 ≤ i → 6 ≤ j → ∀ᶠ n : ℕ in atTop, Even n →
      (harvest n i).card * log n^2 ≤ (orchard n i j).card * log n^2 + C * capacityAt n := by
  obtain ⟨C,hC,h⟩ := clipped_cost
  refine ⟨C+1,by positivity,?_⟩
  intro i j hi hj
  filter_upwards [cut_ge_nat 6 65536,cut_ge_nat i 4,cut_ge_nat j 1,
    eventually_ge_atTop 4096,cut_large i 2 2] with n hy hz hu hn hl ev
  let A := harvest n i
  let B := modest n i (start n) (stop n) \ refined n i (start n) (stop n)
  let E := A \ (orchard n i j ∪ B)
  have ht : (A.card:ℝ) ≤ (orchard n i j).card + (B.card:ℝ) + E.card := by
    have hs : A ⊆ orchard n i j ∪ B ∪ E := by
      intro p hp
      exact mem_union.mpr (or_iff_not_imp_left.mpr (fun h => mem_sdiff.mpr ⟨hp,h⟩))
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have he : (E.card:ℝ) * log n^2 ≤ C * capacityAt n := by
    refine h (by omega) ev hi hz E (fun p hp =>
      (harvest_info hy hi hj hu (mem_sdiff.mp hp).1).2.2.1) ?_
    intro p hp
    obtain ⟨ht,hx⟩ := mem_sdiff.mp hp
    have hu' : p ∉ kept n i j (start n) (stop n) :=
      fun h => hx (mem_union_left _ (mem_inter.mpr ⟨ht,h⟩))
    rcases trim_harvest hy hi hj hu ht hu' with h1|h2|h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exact (hx (mem_union_right _ h3)).elim
  have hb : (B.card:ℝ) * log n^2 ≤ capacityAt n := by
    refine (mul_le_mul_of_nonneg_right (count_dropped hn (by omega : 1 ≤ cut n i) (full n))
      (sq_nonneg _)).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_left (Nat.cast_nonneg n) (sigma_ge (by omega) ev))
    have hx : 0 < (cut n i:ℝ) := by exact_mod_cast (by omega : 0 < cut n i)
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hx]
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]
  change (A.card:ℝ) * log n^2 ≤ _
  linarith only [hb,he,mul_le_mul_of_nonneg_right ht (sq_nonneg (log n))]

#print axioms trim_harvest
#print axioms prune

end ZwsAudit.PrimeMark
end
