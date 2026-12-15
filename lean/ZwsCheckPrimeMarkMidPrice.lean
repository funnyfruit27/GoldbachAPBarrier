import ZwsCheckPrimeMarkRightGate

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

def midPower (l : ℕ) := primaryLevel l - 4*quota l
def sparsePower (l : ℕ) := primaryLevel l - 2*quota l

lemma mid_exponents (l : ℕ) :
    (2:ℝ)^primaryLevel l * (2^midLevel l:ℝ)^2 ≤ ((2:ℝ)^(midPower l))^3 := by
  rw [← pow_mul,← pow_add,← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  unfold midLevel secondLevel midPower primaryLevel quota
  omega

lemma sparse_arith (l : ℕ) : sparsePower l = 2 * quota l + midPower l := by
  unfold midPower sparsePower primaryLevel quota
  omega

lemma quota_le (l : ℕ) : quota l ≤ l := Nat.div_le_self ..

lemma quota_grows : Tendsto quota atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop (16*m)] with l hl
  unfold quota
  omega

theorem mid_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 64 ≤ l → ∀ᶠ n : ℕ in atTop, Even n →
      faintScale n (primaryLevel l) (midLevel l) ≤ C*2^(midPower l)*sigma n := by
  obtain ⟨C,hC,h⟩ := scale_upper
  refine ⟨C,hC,?_⟩
  intro l hl
  filter_upwards [h (primaryLevel l),h (midLevel l),eventually_ge_atTop 2]
    with n ha hb hn ev
  have hs := zero_lt_one.trans_le (sigma_ge hn ev)
  have hu : 0 ≤ fullScale n (midLevel l) := mul_nonneg (log_nn _) (localFactor_pos ev _).le
  refine le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    ((faint_cube ev (mid_le l)).trans ?_)
  refine (mul_le_mul (ha ev) (pow_le_pow_left₀ hu (hb ev) 2)
    (sq_nonneg _) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (mid_exponents l)
    (by positivity : 0 ≤ C^3 * sigma n^3)]

#print axioms mid_exponents
#print axioms sparse_arith
#print axioms quota_le
#print axioms quota_grows
#print axioms mid_upper

end ZwsAudit.PrimeMark
end
