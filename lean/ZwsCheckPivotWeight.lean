import ZwsCheckPivotMerge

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

lemma ratio_one (hz : 4 ≤ z) (hu : z ≤ n) : 1 ≤ log n / log z :=
  (one_le_div (log_pos (by exact_mod_cast (by omega : 1 < z)))).mpr (log_order hu)

theorem moment_from_kernel (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ z)
    (hy : z^12 ≤ n) (hq : Q^4 ≤ n) (hg : ∀ p ∈ U, Twins.both n z p)
    (H : ∀ b : Bool, gcdForm (coefAt z b) Q ≤ C * gainAt n b ^ 2) :
    ∑ p ∈ U, plain Q p ^ 2 ≤ (64*C+40) * capacityAt n * (log n / log z)^2 := by
  have hQ := (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) Q).trans hq
  have hx := capacity_nonneg hn ev
  refine (expanded hn ev hz hQ hg).trans ?_
  have H₀ := H false
  have H₁ := H true
  simp only [gainAt,Bool.false_eq_true,ite_false,ite_true,one_pow,mul_one] at H₀ H₁
  have he := add_le_add (mul_le_mul_of_nonneg_left H₀ (sq_nonneg (log n))) H₁
  refine (add_le_add (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 32 * capacityAt n / log z ^ 2)) (negligible hn ev hz hy hq)).trans_eq ?_
  rw [div_pow]
  ring

theorem moment :
    ∃ C : ℝ, 0 < C ∧ ∀ {z n Q : ℕ}, 2 ≤ n → Even n → 4 ≤ z → z^12 ≤ n →
      Q^4 ≤ n → ∀ U : Finset ℕ, (∀ p ∈ U, Twins.both n z p) →
      ∑ p ∈ U, plain Q p ^ 2 ≤ C * capacityAt n * (log n / log z) ^ 3 := by
  obtain ⟨K,hK,h⟩ := form_upper
  refine ⟨64*K+40,by positivity,?_⟩
  intro z n Q hn ev hz hy hq U hg
  have hu := (Nat.le_self_pow (by decide : (12:ℕ) ≠ 0) z).trans hy
  have hQ := (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) Q).trans hq
  have hc := capacity_nonneg hn ev
  have hh (b : Bool) : gcdForm (coefAt z b) Q ≤ K * (log n / log z) * gainAt n b ^ 2 :=
    (h hz hu hQ b).trans_eq (by ring)
  refine (moment_from_kernel hn ev hz hy hq hg hh).trans ?_
  have he := ratio_one hz hu
  have hx : 64*(K*(log n/log z))+40 ≤ (64*K+40)*(log n/log z) := by linarith only [he]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hc)
    (sq_nonneg (log n/log z))).trans_eq ?_
  ring

#print axioms ratio_one
#print axioms moment_from_kernel
#print axioms moment

end ZwsAudit.Pivot
end
