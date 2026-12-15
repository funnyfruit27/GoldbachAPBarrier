import ZwsCheckPrimeMarkLatticeAbel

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

variable {z w : Triplet}

def congrValue (n : ℕ) (z w : Triplet) (p : ℕ) :=
  pairMask n (latticeMod w) (latticeMod z) p * latticeWeight n z p * latticeWeight n w (n-p)
def congrExpected (n : ℕ) (z w : Triplet) :=
  Coupled.rate n (latticeMod w) (latticeMod z) *
    ∑ p ∈ centralZone n, latticeWeight n z p * latticeWeight n w (n-p)

def congrMain (n D H : ℕ) :=
  ∑ z ∈ latticeBox n D, ∑ w ∈ latticeBox n H, congrExpected n z w

lemma congr_expansion (hn : 4096 ≤ n) (hz : 1 ≤ tunedCut n) (hd : D ≤ 8*standard n)
    (hh : H ≤ 8*standard n) :
    gateBill n D H =
    ∑ z ∈ latticeBox n D, ∑ w ∈ latticeBox n H, ∑ p ∈ centralZone n, congrValue n z w p := by
  conv_rhs =>
    arg 2
    ext z
    rw [sum_comm]
  rw [sum_comm (s:=latticeBox n D)]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨_,_,_,_,h1,h2⟩ := zone_info hn hp
  rw [gatePair,gate_expand h1 hz hd,gate_expand h2 hz hh,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases h3 : latticeMod z ∣ p <;> by_cases h4 : latticeMod w ∣ n-p <;>
    simp [congrValue,pairMask,divides,h3,h4]

theorem congr_local (hn : 4096 ≤ n) (h : logPrices n) (hd : D ≤ 8*standard n)
    (hh : H ≤ 8*standard n) (hz : z ∈ latticeBox n D) (hw : w ∈ latticeBox n H) :
    |(∑ p ∈ centralZone n, congrValue n z w p) - congrExpected n z w| ≤
      648 * log n ^ 18 := by
  have hs : stop n ≤ n := by unfold stop; omega
  have ht : stable (start n) (stop n)
      (Coupled.delta n (latticeMod w) (latticeMod z)) 2 := fun _ ha hb =>
    crt_count (lattice_pos hw) (lattice_pos hz) ha (hb.trans hs)
  have h1 := lattice_stable (ascending hs) (inv_ascending _) (by norm_num) ht h hn hd hz
  have hl := log_nn n
  have h2 := lattice_stable (descending n _) (inv_descending n _)
    (by positivity) h1 h hn hh hw _ (full n).sorted le_rfl
  rw [congrExpected,mul_sum,← sum_sub_distrib]
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) (h2.trans_eq (by ring))
  intro p _
  simp only [congrValue,Coupled.delta,id_eq]
  ring

#print axioms congr_expansion
#print axioms congr_local

end ZwsAudit.PrimeMark
end
