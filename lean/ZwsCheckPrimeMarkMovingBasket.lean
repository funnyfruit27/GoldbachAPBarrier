import ZwsCheckPrimeMarkFloor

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

def gate (y h : ℕ) : Basket :=
  glued (retain (later 4 y) h) (Cap.primesTo 4).powerset

lemma gate_ok (hy : 4 ≤ y) (h : ℕ) : valid (gate y h) (Cap.primesTo y) := by
  have ha := glue_valid (selected (later 4 y) h)
    (show valid (Cap.primesTo 4).powerset (Cap.primesTo 4) from Subset.refl _)
  rwa [together hy] at ha

lemma gate_card (hv : V ∈ gate y h) : V.card ≤ h+4 := by
  obtain ⟨⟨S,T⟩,hh,rfl⟩ := mem_image.mp hv
  obtain ⟨hs,ht⟩ := mem_product.mp hh
  have hh' : T ⊆ Icc 2 4 := (mem_powerset.mp ht).trans (filter_subset ..)
  have hc := card_le_card hh'
  rw [Nat.card_Icc] at hc
  exact (card_union_le S T).trans (Nat.add_le_add (mem_filter.mp hs).2 (by omega))

lemma gate_size (hy : 4 ≤ y) (hf : y^(h+4) ≤ Nat.sqrt Q) (hv : V ∈ gate y h) :
    modulus V ∈ Icc 1 (Nat.sqrt Q) := by
  have ht := (gate_ok hy h).sub hv
  refine mem_Icc.mpr ⟨mod_pos fun q hq => prime_at _ q (ht hq),?_⟩
  refine le_trans ?_ ((Nat.pow_le_pow_right (by omega : 1 ≤ y) (gate_card hv)).trans hf)
  unfold modulus
  rw [← prod_const]
  exact Finset.prod_le_prod fun q hq => (mem_Icc.mp (mem_filter.mp (ht hq)).1).2

lemma gate_shallow (hy : 4 ≤ y) (hf : y^(h+4) ≤ Nat.sqrt Q) :
    shallow Q (gate y h) := by
  have hh (S) (hs : S ∈ gate y h) : ∀ q ∈ S, Nat.Prime q :=
    fun q hq => prime_at _ q ((gate_ok hy h).sub hs hq)
  refine ⟨glue_one (unit ..) (mem_powerset.mpr (empty_subset _)),?_,?_⟩
  · have hu : (gate y h).card ≤ (Icc 1 (Nat.sqrt Q)).card := by
      refine card_le_card_of_injOn modulus (fun S hs => gate_size hy hf hs) ?_
      exact fun S hs T ht he => mod_inj (hh S hs) (hh T ht) he
    rw [Nat.card_Icc] at hu
    have ht := card_le_card (erase_subset ∅ (gate y h))
    omega
  intro S hs
  obtain ⟨h1,h2⟩ := mem_erase.mp hs
  have hh' := mem_Icc.mp (gate_size hy hf h2)
  obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr h1
  exact mem_Icc.mpr ⟨(hh S h2 q hq).two_le.trans
    (Nat.le_of_dvd hh'.1 (dvd_prod_of_mem (fun q => q) hq)),hh'.2⟩

lemma gate_error (hp : 0 < p) (ht : p < n) (hy : 4 ≤ y) (h : ℕ) :
    lossAt n y (gate y h) p ≤
      if Twins.both n 4 p ∧ h < peak n p then 2 * largeFee n p else 0 := by
  have ht' := point_step hp ht hy h
    (show valid (Cap.primesTo 4).powerset (Cap.primesTo 4) from Subset.refl _)
  have he : packet (Cap.primesTo 4).powerset = survival 4 :=
    funext fun m => (full_packet (prime_at _) m).trans (as_clean _ _)
  have hz : lossAt n 4 (Cap.primesTo 4).powerset p = 0 := by
    rw [lossAt,he,sub_self,abs_zero,mul_zero]
  rwa [hz,zero_add] at ht'

#print axioms gate_ok
#print axioms gate_card
#print axioms gate_size
#print axioms gate_shallow
#print axioms gate_error

end ZwsAudit.PrimeMark
end
