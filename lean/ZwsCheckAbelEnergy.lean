import ZwsCheckAbelFiniteSum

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

theorem fair_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ {z n Q : ℕ}, Room z n → Q ≤ n → energyAt z Q ≤ C := by
  obtain ⟨C,hC,h⟩ := energy_paid
  obtain ⟨K,hK,h1⟩ := Pivot.mass_bound
  refine ⟨C*K,by positivity,?_⟩
  intro z n Q r hQ
  have hl := r.pos
  have hm : log (max z Q : ℕ) ≤ log z + log Q := by
    rcases le_total z Q with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left hl.le
    rw [max_eq_left h]
    exact le_add_of_nonneg_right (log_nn _)
  have he := h1 r.large (le_max_left z Q) (le_max_right z Q)
  have hf := he.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hl.le) hK.le)
  refine le_of_mul_le_mul_left ?_ (add_pos_of_pos_of_nonneg hl (log_nn Q))
  refine ((h r hQ).trans (mul_le_mul_of_nonneg_left hf (by positivity))).trans_eq ?_
  field_simp

lemma zero_column (ha : a ∈ words z Q) :
    (a.totient:ℝ) * columnAt (coefAt z false) Q a ^ 2 ≤ (a:ℝ)⁻¹ * intensity z Q a := by
  have hh : coefAt z false = Zero.clean (Crown.screen z) := by
    funext d
    simp [coefAt,gainAt]
  have h1 := (mem_Icc.mp (in_word ha)).1
  have ht : (a.totient:ℝ) ≤ a := by exact_mod_cast Nat.totient_le a
  rw [hh,ray_eq _ _ h1,mul_pow,div_pow]
  have hb := pow_le_pow_left₀ (abs_nonneg _) (clean_small (Crown.screen z) a) 2
  rw [sq_abs,one_pow] at hb
  refine (mul_le_mul ht (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hb (sq_nonneg _)) (sq_nonneg _))
    (by positivity) (by positivity)).trans_eq ?_
  unfold intensity sm
  field_simp

theorem zero_form (z Q : ℕ) :
    gcdForm (coefAt z false) Q ≤ energyAt z Q := by
  rw [diagonal_words]
  exact sum_le_sum fun _ ha => zero_column ha

#print axioms fair_energy
#print axioms zero_column
#print axioms zero_form

end ZwsAudit.Abel
end
