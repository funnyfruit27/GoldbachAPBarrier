import ZwsCheckPrimeMarkMovingBox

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

def corner (D E X : ℕ) := (family X).filter fun v => D < v.1 ∧ E < v.2

def livePairs (n p D E X : ℕ) :=
  (bigAtoms D p ×ˢ bigAtoms E (n-p)).filter fun v => X < v.1 * v.2

def primePart (n p D E X : ℕ) :=
  ∑ v ∈ livePairs n p D E X, log v.1 * log v.2

def rayValue (n D E X p : ℕ) :=
  primePart n p D E X * Tune.profile (standard n) p / log p

def raySum (n a b D E X : ℕ) :=
  ∑ p ∈ tunedSet n a b, rayValue n D E X p

lemma corner_mem (n p D E X : ℕ) :
    (p.primeFactors ×ˢ (n-p).primeFactors) ∩ corner D E X =
    (bigAtoms D p ×ˢ bigAtoms E (n-p)).filter fun v => v.1 * v.2 ≤ X := by
  ext v
  simp only [mem_inter,mem_product,mem_filter,bigAtoms,corner,family_iff]
  refine ⟨fun h => ⟨⟨⟨h.1.1,h.2.2.1⟩,h.1.2,h.2.2.2⟩,h.2.1.2⟩,fun h => ?_⟩
  have ht := (Nat.mem_primeFactors.mp h.1.1.1).1.one_lt
  have hu := (Nat.mem_primeFactors.mp h.1.2.1).1.pos
  exact ⟨⟨h.1.1.1,h.1.2.1⟩,⟨ht.trans_le (Nat.le_mul_of_pos_right _ hu),h.2⟩,
    h.1.1.2,h.1.2.2⟩

lemma corner_sum (n p D E X : ℕ) :
    primePart n p D E X = upperLog D p * upperLog E (n-p) -
      atomicSum true true (corner D E X) n p := by
  rw [eq_sub_iff_add_eq,add_comm]
  have h := sum_filter_add_sum_filter_not (bigAtoms D p ×ˢ bigAtoms E (n-p))
    (fun v => v.1 * v.2 ≤ X) (fun v => log v.1 * log v.2)
  rw [sum_product] at h
  simp only [atomicSum,atomicSet,ite_true,corner_mem,logPair,atomicLog,primePart,
    livePairs,upperLog]
  simpa only [not_le,← mul_sum,← sum_mul] using h

lemma ray_split (hn : 4096 ≤ n) (hw : Piece n a b) (hp : p ∈ tunedSet n a b)
    (D E X : ℕ) : rayValue n D E X p =
      signedValue n p - markedPart true false (focusBox D 1) n p -
        markedPart false true (focusBox 1 E) n p +
        markedPart true true (focusBox D E) n p -
        markedPart true true (corner D E X) n p := by
  obtain ⟨_,_,hl,hr,ha,hb⟩ := tunedInfo hn hw hp
  have hv := zero_lt_one.trans_le hl
  have hu := zero_lt_one.trans_le hr
  simp only [rayValue,corner_sum,log_split ha,log_split hb,markedPart,box_left,box_right,
    box_both,normAtom,invLog,ite_true,Bool.false_eq_true,ite_false,max_eq_right hl,
    max_eq_right hr,signedValue,baseValue]
  field_simp
  ring

#print axioms corner_mem
#print axioms corner_sum
#print axioms ray_split

end ZwsAudit.PrimeMark
end
