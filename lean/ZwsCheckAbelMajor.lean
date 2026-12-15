import ZwsCheckAbelLogRay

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

theorem one_form :
    ∃ C : ℝ, 0 < C ∧ ∀ {z n Q : ℕ}, Room z n → Q ≤ n →
      gcdForm (coefAt z true) Q ≤ C * log n ^ 2 := by
  obtain ⟨A,hA,h⟩ := fair_energy
  obtain ⟨K,hK,hK1⟩ := log_bounded
  obtain ⟨B,hB,hB1⟩ := Pivot.mass_bound
  refine ⟨2*A+2*K*B,by positivity,?_⟩
  intro z n Q r hQ
  have hl := r.pos
  have hn := hl.trans_le (log_order r.small)
  rw [diagonal_words]
  have hu (a : ℕ) (ha : a ∈ words z Q) :
      (a.totient:ℝ) * columnAt (coefAt z true) Q a ^ 2 ≤
        2*log n^2 * ((a:ℝ)⁻¹*intensity z Q a) +
          (2*K*log n*log z) * (a:ℝ)⁻¹ := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp (in_word ha)
    have ht : 1 ≤ Q/a := (Nat.le_div_iff_mul_le h1).mpr (by simpa using h2)
    have hx : a * (Q/a) ≤ n := by rw [mul_comm]; exact (Nat.div_mul_le_self Q a).trans hQ
    have hy := mul_le_mul_of_nonneg_left (hK1 r h1 ht hx)
      (by positivity : 0 ≤ 2 * (a:ℝ)⁻¹)
    refine (column_abs ha hQ).trans ?_
    linarith only [hy]
  refine (sum_le_sum hu).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,← energyAt]
  refine (add_le_add (mul_le_mul_of_nonneg_left (h r hQ) (by positivity))
    (mul_le_mul_of_nonneg_left (hB1 r.large r.small hQ) (by positivity))).trans_eq ?_
  field_simp

theorem bounded_form :
    ∃ K : ℝ, 0 < K ∧ ∀ {z n Q : ℕ}, Room z n → Q ≤ n → ∀ b : Bool,
      gcdForm (coefAt z b) Q ≤ K * gainAt n b ^ 2 := by
  obtain ⟨A,hA,h⟩ := fair_energy
  obtain ⟨B,hB,hb⟩ := one_form
  refine ⟨A+B,by positivity,?_⟩
  intro z n Q r hQ b
  cases b
  · simp only [gainAt,Bool.false_eq_true,ite_false,one_pow,mul_one]
    exact (zero_form z Q).trans ((h r hQ).trans (le_add_of_nonneg_right hB.le))
  exact (hb r hQ).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hA.le) (sq_nonneg _))

#print axioms one_form
#print axioms bounded_form

end ZwsAudit.Abel
end
