import ZwsCheckPrimeMarkFirmCount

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

lemma gain_witness (hv : V ∈ firm n l j) :
    (lot n l j V).Nonempty ∧
      ∃ x ∈ stripRight n l (quota l) (highGroup n l j) V, gain n l x < 0 := by
  obtain ⟨_,ht,hs,hf⟩ := mem_filter.mp hv
  have hc : 0 < lowScore n l j V := (div_pos ht (by norm_num : (0:ℝ) < 8)).trans_le hs
  have hd : 0 < highLoss n l j V := by
    unfold ledgerGap at hf
    linarith only [(abs_le.mp hf).1,mul_lt_mul_of_pos_right (precision_lt l) hc]
  constructor
  · by_contra he
    rw [scaledLot,not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,zero_mul] at ht
    exact lt_irrefl _ ht
  · by_contra! he
    exact (not_le_of_gt hd) (neg_nonpos.mpr (sum_nonneg he))

lemma linked_coprime (hp : p < n) (hx : x < n) (hz : beyond (standard n) p)
    (h1 : modulus V ∣ n-p) (h2 : modulus V ∣ n-x)
    (hd : d ∈ x.divisors) (hu : d ≤ standard n) : d.Coprime (modulus V) := by
  refine Nat.coprime_of_dvd fun r hr ha hb => ?_
  have hn : r ∣ n := by
    simpa only [Nat.sub_add_cancel hx.le] using
      dvd_add (hb.trans h2) (ha.trans (Nat.dvd_of_mem_divisors hd))
  have ht : r ∣ p := by
    simpa only [Nat.sub_sub_self hp.le] using Nat.dvd_sub hn (hb.trans h1)
  exact (hz r hr ht).not_ge ((Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) ha).trans hu)

theorem witness_pair (hl : 4 ≤ l) (hy : 65536 ≤ cut n 6) (hj : 6 ≤ j)
    (hz : 1 ≤ cut n j) (hd : 4 ≤ cut n (secondLevel l)) (hv : V ∈ firm n l j) :
    ∃ p ∈ lot n l j V, ∃ x ∈ stripRight n l (quota l) (highGroup n l j) V,
      x ≠ p ∧ gain n l x < 0 ∧ modulus V ∣ n-p ∧ modulus V ∣ n-x ∧
      ∃ d ∈ x.divisors, shortCut n l < d ∧ d ≤ standard n ∧ d.Coprime (modulus V) := by
  obtain ⟨⟨p,hp⟩,x,hx,ht⟩ := gain_witness hv
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  obtain ⟨hc,he⟩ := mem_filter.mp hx
  have hp' := contained hy hl j (mem_filter.mp ha).1
  have hi : 6 ≤ primaryLevel l := by unfold primaryLevel;omega
  have hh := harvest_info hy hi hj hz (mem_inter.mp (mem_filter.mp ha).1).1
  obtain ⟨h1,_,h2,_⟩ := readable (z:=rightCut n l) (k:=quota l) (mem_filter.mp hp').1 hb
  obtain ⟨h3,_,h4,_⟩ := readable (z:=rightCut n l) (k:=quota l) (mem_filter.mp hc).1 he
  obtain ⟨d,h5,h6,h7⟩ := has_middle (p:=x) (range_short hl hd).2.1 ht
  refine ⟨p,hp,x,hx,?_,ht,h2,h4,d,h5,h6,h7,
    linked_coprime h1 h3 hh.2.2.2.2.1 h2 h4 h5 h7⟩
  rintro rfl
  exact (mem_filter.mp hc).2 (mem_filter.mp hp').2

#print axioms gain_witness
#print axioms linked_coprime
#print axioms witness_pair

end ZwsAudit.PrimeMark
end
