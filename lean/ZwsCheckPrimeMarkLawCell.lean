import ZwsCheckPrimeMarkLawCutoff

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

/-- A conditional distribution of two Boolean prime marks above each residue x.
    The residue x is uniform and the other residue is n-x. -/
def markChance (L : ℝ) (x : ZMod M) : ℝ := if IsUnit x then (L*unitFraction M)⁻¹ else 0

structure MarkLaw (n M : ℕ) (L T : ℝ) where
  mass : ZMod M → Bool → Bool → ℝ
  nn : ∀ x a b, 0 ≤ mass x a b
  prob : ∀ x, ∑ a : Bool, ∑ b : Bool, mass x a b = 1
  left : ∀ x, ∑ b : Bool, mass x true b = markChance L x
  right : ∀ x, ∑ a : Bool, mass x a true = markChance T ((n:ZMod M)-x)

def MarkLaw.avoids (w : MarkLaw n M L T) := ∀ x, w.mass x true true = 0

def markCell (a b z : ℝ) (i j : Bool) : ℝ :=
  if i then (if j then z else a-z) else (if j then b-z else 1-a-b+z)

lemma markCell_pos {a b z : ℝ} (hz : 0 ≤ z) (ha : z ≤ a) (hb : z ≤ b) (hc : a+b ≤ 1+z)
    (i j : Bool) : 0 ≤ markCell a b z i j := by
  cases i <;> cases j <;> norm_num [markCell] <;> linarith

def markBy (n M : ℕ) (L T : ℝ) (f : ZMod M → ℝ)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ markChance L x ∧ f x ≤ markChance T ((n:ZMod M)-x) ∧
      markChance L x + markChance T ((n:ZMod M)-x) ≤ 1 + f x) : MarkLaw n M L T where
  mass x := markCell (markChance L x) (markChance T ((n:ZMod M)-x)) (f x)
  nn x := markCell_pos (h x).1 (h x).2.1 (h x).2.2.1 (h x).2.2.2
  prob x := by simp only [Fintype.sum_bool,markCell,ite_true,Bool.false_eq_true,ite_false];ring
  left x := by simp [markCell]
  right x := by simp [markCell]

lemma mark_bounds (h : 2 ≤ L*unitFraction M) (x : ZMod M) :
    0 ≤ markChance L x ∧ markChance L x ≤ 1/2 := by
  have h1 : 0 < L*unitFraction M := by linarith
  unfold markChance
  split
  · exact ⟨by positivity,(by rw [one_div];exact (inv_le_inv₀ h1 (by norm_num)).mpr h)⟩
  norm_num

def pairLaw (n M : ℕ) (L T C : ℝ) (hl : 2 ≤ L*unitFraction M) (ht : 2 ≤ T*unitFraction M)
    (hc : 0 ≤ C) (hk : C ≤ 2) : MarkLaw n M L T :=
  markBy n M L T (fun x => C * (markChance L x * markChance T ((n:ZMod M)-x))) (by
    intro x
    obtain ⟨h1,h2⟩ := mark_bounds hl x
    obtain ⟨h3,h4⟩ := mark_bounds ht ((n:ZMod M)-x)
    have hu := mul_nonneg h1 h3
    have hv := mul_le_mul_of_nonneg_right hk hu
    refine ⟨mul_nonneg hc hu,hv.trans ?_,hv.trans ?_,?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left h4 h1]
    · nlinarith only [mul_le_mul_of_nonneg_right h2 h3]
    linarith only [h2,h4,mul_nonneg hc hu])

lemma pairLaw_both (n M : ℕ) (L T C : ℝ) (hl : 2 ≤ L*unitFraction M) (ht : 2 ≤ T*unitFraction M)
    (hc : 0 ≤ C) (hk : C ≤ 2) (x : ZMod M) :
    (pairLaw n M L T C hl ht hc hk).mass x true true =
      C * (markChance L x * markChance T ((n:ZMod M)-x)) := rfl

theorem law_avoids (n : ℕ) (hl : 2 ≤ L*unitFraction M) (ht : 2 ≤ T*unitFraction M) :
    ∃ w : MarkLaw n M L T, w.avoids := by
  refine ⟨pairLaw n M L T 0 hl ht le_rfl (by norm_num),fun x => ?_⟩
  rw [pairLaw_both,zero_mul]

lemma MarkLaw.forced (w : MarkLaw n M L T) (x : ZMod M) :
    markChance L x + markChance T ((n:ZMod M)-x) - 1 ≤ w.mass x true true := by
  have hu := w.prob x
  rw [← w.left,← w.right]
  simp only [Fintype.sum_bool] at hu ⊢
  linarith only [hu,w.nn x false false]

#print axioms markCell_pos
#print axioms mark_bounds
#print axioms pairLaw_both
#print axioms law_avoids
#print axioms MarkLaw.forced

end ZwsAudit.PrimeMark
end
