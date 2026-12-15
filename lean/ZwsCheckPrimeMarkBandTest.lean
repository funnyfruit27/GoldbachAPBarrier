import ZwsCheckPrimeMarkBandPoly
import ZwsCheckPrimeMarkBandCount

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

def mix77 (a b c d e f : ℝ) : ℝ := (10*a+10*b+10*c+21*d+5*e+21*f)/77

def mixRule (U V : Finset ℕ) (d : ℕ) : ℝ :=
  mix77 (packetRule (retain U 1) d) (packetRule (retain V 1) d)
    (packetRule (retain (U ∪ V) 2) d) (packetRule (retain U 2) d)
    (packetRule (retain V 2) d) (packetRule (retain U 3) d)

lemma mix_ok (U V : Finset ℕ) (D : ℕ) : unitRule D (mixRule U V) := by
  have hh (W : Finset ℕ) (j : ℕ) : unitRule D (packetRule (retain W j)) :=
    rule_ok D (Twins.unit ..)
  constructor
  · simp only [mixRule,mix77,(hh _ _).1]
    norm_num
  intro i hi
  have hr (W : Finset ℕ) (j : ℕ) := abs_le.mp ((hh W j).2 i hi)
  rw [mixRule,mix77,abs_le]
  constructor <;> linarith only [hr U 1,hr V 1,hr (U ∪ V) 2,hr U 2,hr V 2,hr U 3]

lemma mix_linear (U V : Finset ℕ) (D p : ℕ) :
    stencil D (mixRule U V) p =
    mix77 (stencil D (packetRule (retain U 1)) p) (stencil D (packetRule (retain V 1)) p)
      (stencil D (packetRule (retain (U ∪ V) 2)) p) (stencil D (packetRule (retain U 2)) p)
      (stencil D (packetRule (retain V 2)) p) (stencil D (packetRule (retain U 3)) p) := by
  simp only [stencil,mixRule,mix77,div_mul_eq_mul_div,add_mul,mul_assoc,← sum_div,
    sum_add_distrib,← mul_sum]

lemma small_band (hy : 1 ≤ y) (hw : ∀ q ∈ W, Nat.Prime q) (hu : ∀ q ∈ W, q ≤ y^k)
    (hj : k*j ≤ 30) (p : ℕ) :
    stencil (y^30) (packetRule (retain W j)) p = (altZ (Twins.hits W p).card j : ℝ) := by
  have hh : ∀ V ∈ retain W j, modulus V ≤ y^30 := by
    intro V hv
    have hl := (Twins.selected ..).sub hv
    have hr : k*V.card ≤ 30 := (Nat.mul_le_mul_left k (mem_filter.mp hv).2).trans hj
    refine le_trans ?_ (Nat.pow_le_pow_right hy hr)
    rw [modulus,pow_mul,← prod_const]
    exact Finset.prod_le_prod fun q hq => hu q (hl hq)
  rw [packet_stencil hw (Twins.selected ..) hh,retained_sign hw,partial_alt]

def twoRule (y : ℕ) := mixRule (ProductBox.sliceAt y 9) (ProductBox.sliceAt y 11)
def twoWeight (y p : ℕ) := bandValue (bandHits y 9 p).card (bandHits y 11 p).card

lemma two_apply (hy : 1 ≤ y) (p : ℕ) :
    stencil (y^30) (twoRule y) p = twoWeight y p := by
  have ha : ∀ q ∈ ProductBox.sliceAt y 9, q ≤ y^10 := fun _ h => (ProductBox.in_slice.mp h).2.2
  have hb : ∀ q ∈ ProductBox.sliceAt y 11, q ≤ y^12 := fun _ h => (ProductBox.in_slice.mp h).2.2
  have hc : ∀ q ∈ ProductBox.sliceAt y 9 ∪ ProductBox.sliceAt y 11, q ≤ y^12 := by
    intro q hq
    rcases mem_union.mp hq with h|h
    · exact (ha _ h).trans (Nat.pow_le_pow_right hy (by decide))
    exact hb _ h
  have hd : ∀ q ∈ ProductBox.sliceAt y 9 ∪ ProductBox.sliceAt y 11, Nat.Prime q := by
    intro q hq
    exact (mem_union.mp hq).elim (band_prime y 9 q) (band_prime y 11 q)
  have he : Twins.hits (ProductBox.sliceAt y 9 ∪ ProductBox.sliceAt y 11) p =
      bandHits y 9 p ∪ bandHits y 11 p := by rw [Twins.hits,filter_union]; rfl
  rw [twoRule,mix_linear,small_band hy (band_prime y 9) ha (by decide : 10*1 ≤ 30),
    small_band hy (band_prime y 11) hb (by decide : 12*1 ≤ 30),
    small_band hy hd hc (by decide : 12*2 ≤ 30),he,card_union_of_disjoint (both_hit hy p),
    small_band hy (band_prime y 9) ha (by decide : 10*2 ≤ 30),
    small_band hy (band_prime y 11) hb (by decide : 12*2 ≤ 30),
    small_band hy (band_prime y 9) ha (by decide : 10*3 ≤ 30)]
  unfold twoWeight bandValue bandNumerator mix77
  push_cast
  rfl

#print axioms mix_ok
#print axioms mix_linear
#print axioms small_band
#print axioms two_apply

end ZwsAudit.PrimeMark
end
