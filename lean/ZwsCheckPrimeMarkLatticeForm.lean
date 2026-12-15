import ZwsCheckPrimeMarkLatticeSupport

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

abbrev Triplet := ℕ × ℕ × ℕ
def gateCut (n : ℕ) := tunedCut n ^ sweepDepth n
def latticeBox (n D : ℕ) :=
  Ioc D (8*standard n) ×ˢ (Icc 1 D ×ˢ Icc 1 (gateCut n))
def gateRule (n : ℕ) := binomialRule (sweepDepth n) (tunedCut n)

def localWeight (n d p : ℕ) :=
  edgeA (standard n) d + edgeB (standard n) d * invLog p
def latticeWeight (n : ℕ) (z : Triplet) (p : ℕ) :=
  log p * localWeight n z.1 p * localWeight n z.2.1 p * gateRule n z.2.2
def latticeMod (z : Triplet) := z.1.lcm (z.2.1.lcm z.2.2)

lemma ratio_sum (n D p : ℕ) :
    leanRatio (standard n) D p =
      ∑ d ∈ Icc 1 D, localWeight n d p * divides d p := by
  rw [leanRatio,stencil,stencil,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun d _ => by unfold localWeight; ring

lemma ratio_slab (hd : D ≤ 8*standard n) (p : ℕ) :
    leanRatio (standard n) (8*standard n) p - leanRatio (standard n) D p =
      ∑ d ∈ Ioc D (8*standard n), localWeight n d p * divides d p := by
  have hh : Icc 1 (8*standard n) \ Icc 1 D = Ioc D (8*standard n) := by
    ext d
    rw [Finset.mem_sdiff,mem_Icc,mem_Icc,mem_Ioc]
    omega
  rw [ratio_sum,ratio_sum,← sum_sdiff (Icc_subset_Icc_right hd),hh,add_sub_cancel_right]

lemma lattice_dvd (z : Triplet) (p : ℕ) :
    divides (latticeMod z) p =
      divides z.1 p * (divides z.2.1 p * divides z.2.2 p) := by
  rw [← lcm_link z.2,← lcm_link (z.1,lcmAt z.2)]
  rfl

lemma gate_expand (hp : 1 ≤ log p) (hz : 1 ≤ tunedCut n) (hd : D ≤ 8*standard n) :
    gateValue n D p = ∑ z ∈ latticeBox n D, latticeWeight n z p * divides (latticeMod z) p := by
  have ht : survivor (sweepDepth n) (tunedCut n) p =
      stencil (gateCut n) (gateRule n) p := (binomial_apply hz le_rfl p).symm
  rw [gateValue,lapse_ratio hp,ratio_slab hd,ratio_sum,ht,stencil,latticeBox,sum_product]
  conv_lhs => lhs; lhs; rw [mul_sum]
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_product]
  conv_lhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by rw [lattice_dvd,latticeWeight]; ring

lemma lattice_info {z : Triplet} (hz : z ∈ latticeBox n D) :
    D < z.1 ∧ z.1 ≤ 8*standard n ∧ z.2.1 ∈ Icc 1 D ∧ z.2.2 ∈ Icc 1 (gateCut n) := by
  obtain ⟨h1,h2⟩ := mem_product.mp hz
  exact ⟨(mem_Ioc.mp h1).1,(mem_Ioc.mp h1).2,mem_product.mp h2⟩

lemma lattice_pos {z : Triplet} (hz : z ∈ latticeBox n D) : 1 ≤ latticeMod z := by
  obtain ⟨h1,_,h2,h3⟩ := lattice_info hz
  exact Nat.lcm_pos (by omega) (Nat.lcm_pos (mem_Icc.mp h2).1 (mem_Icc.mp h3).1)

#print axioms ratio_sum
#print axioms ratio_slab
#print axioms lattice_dvd
#print axioms gate_expand
#print axioms lattice_info
#print axioms lattice_pos

end ZwsAudit.PrimeMark
end
