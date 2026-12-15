import ZwsCheckPivotMain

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

def ticket (W : Finset ℕ) (f : ℕ → ℝ) (p : ℕ) :=
  ∑ q ∈ W with p ≤ q, f q

lemma ticket_insert {f : ℕ → ℝ} (h : ∀ x ∈ W, p < x) :
    ticket (insert p W) f p = f p + ∑ q ∈ W, f q := by
  have he : p ∉ W := fun hp => (h _ hp).false
  have hx : (insert p W).filter (p ≤ ·) = insert p W := by
    apply filter_true_of_mem
    intro q hq
    rcases mem_insert.mp hq with rfl|hu
    · exact le_rfl
    exact (h _ hu).le
  rw [ticket,hx,sum_insert he]

lemma ticket_keep {f : ℕ → ℝ} (h : p < q) :
    ticket (insert p W) f q = ticket W f q := by
  simp [ticket,filter_insert,h.not_ge]

lemma single_recip {b t w a : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (hc : (b+(w+t))*a ≤ C*b) :
    w * a^2 ≤ C^2*b^2/(b+t) - C^2*b^2/(b+(w+t)) := by
  have hh : a ≤ C*b/(b+(w+t)) := (le_div_iff₀ (by positivity)).mpr
    (by rwa [mul_comm])
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hh 2) hw).trans ?_
  calc
    _ = C^2*b^2/(b+(w+t)) * (w/(b+(w+t))) := by ring
    _ ≤ C^2*b^2/(b+(w+t)) * (w/(b+t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left hw (by positivity) (by linarith)
    _ = _ := by field_simp; ring

#print axioms ticket_insert
#print axioms ticket_keep
#print axioms single_recip

end ZwsAudit.Abel
end
