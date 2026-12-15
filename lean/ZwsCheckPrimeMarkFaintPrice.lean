import ZwsCheckPrimeMarkCubeDen
import ZwsCheckPrimeMarkGate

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

lemma gate_fourteen (l : ℕ) : 14 ≤ gateAt l := by
  by_contra! ht
  have hx := (gate_lower l).trans (Nat.pow_le_pow_right (by decide) (by omega : gateAt l ≤ 13))
  unfold capAt depthAt at hx
  norm_num at hx
  omega

lemma gate_below (hl : 32 ≤ l) : gateAt l ≤ primaryLevel l :=
  (gate_le hl).trans (by unfold primaryLevel;omega)

lemma exponents (hl : 32 ≤ l) :
    (2:ℝ)^primaryLevel l * (2^gateAt l:ℝ)^2 ≤ ((2:ℝ)^(12*l))^3 := by
  rw [← pow_mul,← pow_add,← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  have hh := gate_le hl
  unfold primaryLevel
  omega

theorem faint_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 32 ≤ l → ∀ᶠ n : ℕ in atTop, Even n →
      faintScale n (primaryLevel l) (gateAt l) ≤ C*2^(12*l)*sigma n := by
  obtain ⟨C,hC,h⟩ := scale_upper
  refine ⟨C,hC,?_⟩
  intro l hl
  filter_upwards [h (primaryLevel l),h (gateAt l),eventually_ge_atTop 2]
    with n ha hb hn ev
  have hs := zero_lt_one.trans_le (sigma_ge hn ev)
  have hu : 0 ≤ fullScale n (gateAt l) := mul_nonneg (log_nn _) (localFactor_pos ev _).le
  refine le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    ((faint_cube ev (gate_below hl)).trans ?_)
  refine (mul_le_mul (ha ev) (pow_le_pow_left₀ hu (hb ev) 2)
    (sq_nonneg _) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (exponents hl)
    (by positivity : 0 ≤ C^3 * sigma n^3)]

#print axioms gate_fourteen
#print axioms gate_below
#print axioms exponents
#print axioms faint_upper

end ZwsAudit.PrimeMark
end
