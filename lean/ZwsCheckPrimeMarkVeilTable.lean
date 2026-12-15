import ZwsCheckPrimeMarkVeilReady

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

def fourCell (a b c d x y : ℝ) := d + (b-d)*x + (c-d)*y + (a-b-c+d)*(x*y)
def vTable (both : Bool) (b d x y : ℝ) :=
  if both then
    fourCell 1 (-(d/(1-d))) (-(d/(1-d))) (b*d/(1-2*b+b*d)) x y
  else
    fourCell 1 1 (-(d/(1-d))) (-(b*(1-d)/(1-2*b+b*d))) x y

lemma StableOdds.slots (h : StableOdds C Z) :
    0 < 1-Z ∧ 0 < 1-2*C+C*Z ∧ Z/(1-Z) ∈ Set.Icc (0:ℝ) 1 ∧
      C*(1-Z)/(1-2*C+C*Z) ∈ Set.Icc (0:ℝ) 1 ∧
      C*Z/(1-2*C+C*Z) ∈ Set.Icc (0:ℝ) 1 := by
  have h1 : 0 < 1-Z := by linarith only [h.dhalf]
  have h2 := mul_pos h.bpos h1
  have h3 := h2.trans h.feasible
  have h4 := mul_pos h.bpos h.dpos
  exact ⟨h1,h3,⟨(div_pos h.dpos h1).le,(div_le_one h1).2 (by linarith only [h.dhalf])⟩,
    ⟨(div_pos h2 h3).le,(div_le_one h3).2 h.feasible.le⟩,
    ⟨(div_pos h4 h3).le,(div_le_one h3).2 (by linarith only [h.bhalf])⟩⟩

lemma vTable_bounds (h : StableOdds C Z) (both : Bool) {x y : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    |vTable both C Z x y| ≤ 1 := by
  obtain ⟨_,_,⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ := h.slots
  rw [abs_le]
  cases both <;> rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp only [vTable,fourCell,ite_true,Bool.false_eq_true,ite_false] <;>
    constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

lemma vTable_left (C Z y : ℝ) : vTable false C Z 1 y = 1 := by
  simp only [vTable,fourCell,Bool.false_eq_true,ite_false]
  ring

lemma vTable_right (h : StableOdds C Z) (both : Bool) (x : ℝ) :
    vTable both C Z x 1 = (x-Z)/(1-Z) := by
  have hp := h.slots.1
  cases both <;> simp only [vTable,fourCell,ite_true,Bool.false_eq_true,ite_false] <;>
    field_simp <;> ring

lemma vTable_flip (C Z x y : ℝ) : vTable true C Z x y = vTable true C Z y x := by
  simp only [vTable,fourCell,ite_true]
  ring

#print axioms StableOdds.slots
#print axioms vTable_bounds
#print axioms vTable_left
#print axioms vTable_right
#print axioms vTable_flip

end ZwsAudit.PrimeMark
end
