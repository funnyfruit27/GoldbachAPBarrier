import ZwsCheckAbelReciprocal

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Abel
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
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
open ZwsAudit.Pivot hiding Remaining
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma telescoping_aux {b : ℝ} (hb : 0 < b) (W : Finset ℕ) (f u : ℕ → ℝ)
    (hf : ∀ p ∈ W, 0 ≤ f p) (hu : ∀ p ∈ W, (b+ticket W f p)*|u p| ≤ C*b) :
    (∑ p ∈ W, f p * u p ^ 2) + C^2*b^2/(b+∑ q ∈ W, f q) ≤ C^2*b := by
  induction W using Finset.induction_on_min with
  | empty =>
    simp only [sum_empty,add_zero,zero_add]
    exact le_of_eq (by field_simp)
  | insert p W h ih =>
    have hp : p ∉ W := fun t => (h _ t).false
    have h1 (q : ℕ) (hq : q ∈ W) := hf q (mem_insert_of_mem hq)
    have h2 (q : ℕ) (hq : q ∈ W) : (b+ticket W f q)*|u q| ≤ C*b := by
      rw [← ticket_keep (h q hq)]
      exact hu _ (mem_insert_of_mem hq)
    have h3 := hu _ (mem_insert_self p W)
    rw [ticket_insert h] at h3
    have h4 := single_recip hb (sum_nonneg h1) (hf p (mem_insert_self p W))
      (abs_nonneg _) h3
    rw [sq_abs] at h4
    rw [sum_insert hp,sum_insert hp]
    linarith only [h4,ih h1 h2]

theorem telescoping {b : ℝ} (hb : 0 < b) (W : Finset ℕ) (f u : ℕ → ℝ)
    (hf : ∀ p ∈ W, 0 ≤ f p) (hu : ∀ p ∈ W, (b+ticket W f p)*|u p| ≤ C*b) :
    ∑ p ∈ W, f p * u p ^ 2 ≤ C^2*b := by
  have ht := sum_nonneg hf
  exact (le_add_of_nonneg_right (by positivity)).trans (telescoping_aux hb W f u hf hu)

#print axioms telescoping_aux
#print axioms telescoping

end ZwsAudit.Abel
end
