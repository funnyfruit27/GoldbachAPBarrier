import ZwsCheckPivotEuler

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Pivot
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma ray_term (hQ : Q ≤ n) (ha : a ∈ words z Q) (b : Bool) :
    (a.totient:ℝ) * columnAt (coefAt z b) Q a ^ 2 ≤
      16 * gainAt n b ^ 2 * (a:ℝ)⁻¹ := by
  have ht : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
  have hh := pow_le_pow_left₀ (abs_nonneg _) (ray_estimate hQ ht z b) 2
  rw [sq_abs] at hh
  have hu : (a.totient:ℝ) ≤ a := by exact_mod_cast Nat.totient_le a
  refine (mul_le_mul hu hh (sq_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_
  field_simp
  ring

theorem form_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ {n z Q : ℕ}, 4 ≤ z → z ≤ n → Q ≤ n → ∀ b : Bool,
      gcdForm (coefAt z b) Q ≤ C * gainAt n b ^ 2 * (log n / log z) := by
  obtain ⟨K,hK,h⟩ := mass_bound
  refine ⟨16*K,by positivity,?_⟩
  intro n z Q hz hn hQ b
  rw [diagonal_words]
  refine (sum_le_sum (fun _ ha => ray_term hQ ha b)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (h hz hn hQ)
    (by positivity : 0 ≤ 16 * gainAt n b ^ 2)).trans_eq (by ring)

#print axioms ray_term
#print axioms form_upper

end ZwsAudit.Pivot
end
