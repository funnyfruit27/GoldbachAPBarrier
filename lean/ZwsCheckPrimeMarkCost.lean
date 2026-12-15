import ZwsCheckPrimeMarkFits

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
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

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

lemma prime_column (hn : 1 ≤ n) (hk : slots i * 2^k ≤ 2^i) (ha : FitsAt n i C A)
    (hf : Allowed n i k F) (h : Edges n a b (standard n) L T) (hv : v ∈ F) :
    |column n a b (standard n) A v| ≤ (cut n k:ℝ)^2 * (L+T) := by
  rw [unfold_column]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hc := h.nn
  have ht := h.nonneg
  have hx : (A.card : ℝ) ≤ cut n k := Nat.cast_le.mpr (fits_count hn hk ha)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hx 2) (by positivity : 0 ≤ L+T))
  rw [sq,mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun S hS => (abs_sum_le_sum_abs ..).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun V hV =>
    atom_price h hf hv (fits_support hn hk ha hS) (fits_support hn hk ha hV)

theorem prime_cost (hn : 1 ≤ n) (hk : slots i * 2^k ≤ 2^i) (ha : FitsAt n i C A)
    (hf : Allowed n i k F) (hw : disk F w) (h : Edges n a b (standard n) L T) :
    |roughTest F w n a b A| ≤ F.card * ((cut n k:ℝ)^2 * (L+T)) := by
  rw [unfold_test,← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v hv => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hw _ hv)).trans
    (prime_column hn hk ha hf h hv)

#print axioms prime_column
#print axioms prime_cost

end ZwsAudit.PrimeMark
end
