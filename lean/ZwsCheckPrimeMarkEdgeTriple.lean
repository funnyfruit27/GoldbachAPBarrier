import ZwsCheckPrimeMarkEdgeLcm
import ZwsCheckPrimeMarkEdgeRoom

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

def triplePart (n : ℕ) (i : Bool) := if i then edgeB (standard n) else edgeA (standard n)
def partPow (i : Bool) := if i then 1 else (0:ℕ)

def tripleCoeff (n X Y : ℕ) (i j k : Bool) :=
  dualWeight (triplePart n i) (zipped X Y (triplePart n j) (triplePart n k))

def tripleSmall (n D X Y : ℕ) (i j k : Bool) (p : ℕ) :=
  boxProbe n D (X*Y) (tripleCoeff n X Y i j k) p *
    invLog p ^ partPow i * invLog (n-p) ^ (partPow j + partPow k)

def threeTerms (n D X Y p : ℕ) :=
  signedValue n p * leanRatio (standard n) D p *
    leanRatio (standard n) X (n-p) * leanRatio (standard n) Y (n-p)

lemma triple_basic (hd : 1 ≤ D) (hx : 1 ≤ X) (hy : 1 ≤ Y) (n p : ℕ) (i j k : Bool) :
    tripleSmall n D X Y i j k p =
    (stencil D (triplePart n i) p * (stencil X (triplePart n j) (n-p) * stencil Y (triplePart n k) (n-p)) -
      triplePart n i 1 * (triplePart n j 1 * triplePart n k 1)) * signedValue n p *
        invLog p ^ partPow i * invLog (n-p) ^ (partPow j + partPow k) := by
  rw [← zip_stencil,← zip_one hx hy,dual_product hd (Nat.mul_pos hx hy),add_sub_cancel_left]
  rfl

set_option maxHeartbeats 1200000 in
theorem expand_triple (hq : 1 ≤ standard n) (hd : 1 ≤ D) (hx : 1 ≤ X) (hy : 1 ≤ Y) (p : ℕ) :
    threeTerms n D X Y p = signedValue n p +
      ∑ i : Bool, ∑ j : Bool, ∑ k : Bool, tripleSmall n D X Y i j k p := by
  simp only [Fintype.sum_bool,triple_basic hd hx hy,triplePart,partPow,Bool.false_eq_true,ite_false,
    ite_true,(edge_unit hq).1,(edge_unit hq).2,threeTerms,leanRatio,pow_zero,pow_one]
  ring

lemma triple_prices (hc : ∀ d ∈ Icc 1 n, |edgeA (standard n) d| ≤ log n ^ 4 ∧
    |edgeB (standard n) d| ≤ log n ^ 4) (hd : D ≤ n) (hx : X ≤ n) (hy : Y ≤ n)
    (i j k : Bool) : ∀ v ∈ focusBox D (X*Y),
      |tripleCoeff n X Y i j k v| ≤ log n ^ 12 * markWeight 0 2 v := by
  have hh (l : Bool) (J : ℕ) (hj : J ≤ n) (d) (h : d ∈ Icc 1 J) :
      |triplePart n l d| ≤ log n ^ 4 := by
    have hm := hc d (Icc_subset_Icc_right hj h)
    cases l
    · exact hm.1
    exact hm.2
  intro v hv
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_erase.mp hv).2
  rw [tripleCoeff,dualWeight,abs_mul]
  refine (mul_le_mul (hh i D hd _ ha) (zip_size (mem_Icc.mp hb).1 (hh j X hx) (hh k Y hy))
    (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [markWeight]
  ring

#print axioms triple_basic
#print axioms expand_triple
#print axioms triple_prices

end ZwsAudit.PrimeMark
end
