import ZwsCheckPrimeMarkMovingTilt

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

def smallAtoms (h p : ℕ) := p.primeFactors.filter (fun q => q ≤ h)
def bigAtoms (h p : ℕ) := p.primeFactors.filter (fun q => h < q)
def lowLog (h p : ℕ) := ∑ q ∈ smallAtoms h p, log q
def upperLog (h p : ℕ) := ∑ q ∈ bigAtoms h p, log q
def atomBox (D E : ℕ) := Icc 1 D ×ˢ Icc 1 E
def focusBox (D E : ℕ) := (atomBox D E).erase (1,1)

lemma log_split (hs : Squarefree p) (D : ℕ) : upperLog D p = log p - lowLog D p := by
  rw [eq_sub_iff_add_eq,add_comm]
  have ht := sum_filter_add_sum_filter_not p.primeFactors (fun q => q ≤ D) (fun q => log q)
  rw [Sieve.log_factors,Nat.prod_primeFactors_of_squarefree hs] at ht
  simpa only [upperLog,lowLog,smallAtoms,bigAtoms,not_le] using ht

lemma in_focus (hd : D*E ≤ X) : focusBox D E ⊆ family X := by
  intro v hv
  obtain ⟨hx,h⟩ := mem_erase.mp hv
  obtain ⟨hl,hr⟩ := mem_product.mp h
  obtain ⟨h1,h2⟩ := mem_Icc.mp hl
  obtain ⟨h3,h4⟩ := mem_Icc.mp hr
  refine family_iff.mpr ⟨?_,(Nat.mul_le_mul h2 h4).trans hd⟩
  by_contra! ht
  have he := (Nat.le_mul_of_pos_right v.1 h3).trans ht
  have hf := (Nat.le_mul_of_pos_left v.2 h1).trans ht
  exact hx (Prod.ext (le_antisymm he h1) (le_antisymm hf h3))

lemma mem_small {D q : ℕ} :
    q ∈ smallAtoms D p ↔ q ∈ p.primeFactors ∧ q ∈ Icc 1 D := by
  rw [smallAtoms,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.1,(Nat.mem_primeFactors.mp h.1).1.pos,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

lemma in_small (h : q ∈ p.primeFactors) : q ≠ 1 :=
  (Nat.mem_primeFactors.mp h).1.ne_one

lemma box_left (n p D : ℕ) :
    atomicSum true false (focusBox D 1) n p = lowLog D p := by
  have ht : (p.primeFactors ×ˢ ({1} : Finset ℕ)) ∩ focusBox D 1 =
      smallAtoms D p ×ˢ ({1} : Finset ℕ) := by
    ext ⟨i,j⟩
    simp only [mem_inter,mem_product,mem_singleton,focusBox,mem_erase,atomBox,
      mem_small]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.2.1⟩,h.1.2⟩,fun h =>
      ⟨⟨h.1.1,h.2⟩,fun he => in_small h.1.1 (congrArg Prod.fst he),h.1.2,mem_Icc.mpr ⟨h.2.ge,h.2.le⟩⟩⟩
  simp only [atomicSum,atomicSet,Bool.false_eq_true,ite_true,ite_false,ht,sum_product]
  simp [logPair,atomicLog,lowLog]

lemma box_right (n p E : ℕ) :
    atomicSum false true (focusBox 1 E) n p = lowLog E (n-p) := by
  have ht : (({1} : Finset ℕ) ×ˢ (n-p).primeFactors) ∩ focusBox 1 E =
      ({1} : Finset ℕ) ×ˢ smallAtoms E (n-p) := by
    ext ⟨i,j⟩
    simp only [mem_inter,mem_product,mem_singleton,focusBox,mem_erase,atomBox,
      mem_small]
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2.2⟩,fun h =>
      ⟨⟨h.1,h.2.1⟩,fun he => in_small h.2.1 (congrArg Prod.snd he),mem_Icc.mpr ⟨h.1.ge,h.1.le⟩,h.2.2⟩⟩
  simp only [atomicSum,atomicSet,Bool.false_eq_true,ite_true,ite_false,ht,sum_product]
  simp [logPair,atomicLog,lowLog]

lemma box_both (n p D E : ℕ) :
    atomicSum true true (focusBox D E) n p = lowLog D p * lowLog E (n-p) := by
  have ht : (p.primeFactors ×ˢ (n-p).primeFactors) ∩ focusBox D E =
      smallAtoms D p ×ˢ smallAtoms E (n-p) := by
    ext ⟨i,j⟩
    simp only [mem_inter,mem_product,focusBox,mem_erase,atomBox,mem_small]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.2.1⟩,h.1.2,h.2.2.2⟩, fun h =>
      ⟨⟨h.1.1,h.2.1⟩,fun he => in_small h.1.1 (congrArg Prod.fst he),h.1.2,h.2.2⟩⟩
  simp only [atomicSum,atomicSet,ite_true,ht,logPair,atomicLog,sum_product,lowLog,
    ← mul_sum,← sum_mul]

#print axioms log_split
#print axioms in_focus
#print axioms mem_small
#print axioms in_small
#print axioms box_left
#print axioms box_right
#print axioms box_both

end ZwsAudit.PrimeMark
end
