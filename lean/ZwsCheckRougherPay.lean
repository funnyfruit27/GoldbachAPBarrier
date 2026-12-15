import ZwsCheckRougherPrice

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma square_to_abs {y : ℝ} (hl : 1 < log n) (hq : 1 ≤ Q)
    (hs : slack n Q j α)
    (h1 : y^2 ≤ 4356 * (n:ℝ)^2 * envelope n ^ 14 * T)
    (h2 : (Q:ℝ)^α * T ≤ C * log n ^ 6)
    (h3 : 4356 * C * envelope n ^ 14 * log n ^ 6 ≤ log n ^ 22) :
    |y| ≤ n / (log n)^j := by
  have hh : 0 < log n := by linarith
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (Nat.cast_nonneg n)
  rw [mul_pow,sq_abs]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < log n ^ 22)
  calc
    _ = log n ^ (22+2*j) * y^2 := by rw [pow_add,mul_comm 2,pow_mul];ring
    _ ≤ (Q:ℝ)^α * (4356 * (n:ℝ)^2 * envelope n ^ 14 * T) :=
      mul_le_mul (hs.pay hl hq) h1 (sq_nonneg _) (by positivity)
    _ = 4356 * (n:ℝ)^2 * envelope n ^ 14 * ((Q:ℝ)^α * T) := by ring
    _ ≤ 4356 * (n:ℝ)^2 * envelope n ^ 14 * (C * log n ^ 6) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (4356 * C * envelope n ^ 14 * log n ^ 6) * (n:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)

theorem combine (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ Q, permitted n Q → ∀ z α, ScaleFits n z α →
    ∀ j, slack n Q j α → ∀ U, tiny z U → ∀ a b, Piece n a b →
    |exactPairs n a b - assessment n a b Q (modulus U)| ≤ loss n Q a b ε + n / log n ^ j := by
  obtain ⟨K,hK,hx⟩ := refined_price
  filter_upwards [set_up g he,cost_exp K hK] with n hr hc ev Q hq z α ht j hs U hu a b hw
  obtain ⟨C,T,h,hb⟩ := hr ev Q hq
  have hl : 1 < log n := lt_of_lt_of_le (by norm_num) h.high
  have hp := hx n (by have := h.big;omega) hl z α ht U hu Q
  have hd := square_to_abs hl h.startQ hs (assessment_square h hw (modulus U)) hp hc
  rw [abs_sub_comm] at hd
  exact (abs_sub_le _ _ _).trans (add_le_add
    (((inclusion_rules _ _).compare h hw).trans (hb _ _)) hd)

#print axioms square_to_abs
#print axioms combine

end ZwsAudit.Rougher
end
