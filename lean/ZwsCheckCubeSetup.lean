import ZwsCheckRiseProbe
import ZwsCheckShellNet

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def ampl (j : ℕ) := (2:ℝ)^j
def period (j : ℕ) := (ampl j)⁻¹
def envelope (n j q : ℕ) := min 2 (2 * sqrt (ampl j * coordinate n q))
def tight (n j q : ℕ) := min 2 (2 * (ampl j * coordinate n q))
def localExp (n j : ℕ) := ∑ q ∈ (Icc 1 n).filter Nat.Prime, envelope n j q / q
def tiny (n m j : ℕ) := m.primeFactors.filter (fun q => coordinate n q < period j)

lemma ampl_one (j : ℕ) : 1 ≤ ampl j :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
lemma ampl_pos (j : ℕ) : 0 < ampl j := zero_lt_one.trans_le (ampl_one j)
lemma period_pos (j : ℕ) : 0 < period j := inv_pos.mpr (ampl_pos j)
lemma period_one (j : ℕ) : period j ≤ 1 := inv_le_one_of_one_le₀ (ampl_one j)
lemma product_period (j : ℕ) : ampl j * period j = 1 := mul_inv_cancel₀ (ampl_pos j).ne'
lemma x_nn (n q : ℕ) : 0 ≤ coordinate n q :=
  div_nonneg (Real.log_natCast_nonneg q) (Real.log_natCast_nonneg n)
lemma env_nn (n j q : ℕ) : 0 ≤ envelope n j q :=
  le_min (by norm_num) (by positivity)
lemma env_max (n j q : ℕ) : envelope n j q ≤ 11/5 :=
  le_trans (min_le_left _ _) (by norm_num)
lemma cap_nn (n j q : ℕ) : 0 ≤ tight n j q :=
  le_min (by norm_num) (mul_nonneg (by norm_num) (mul_nonneg (ampl_pos j).le (x_nn n q)))

lemma comparison (n j q : ℕ) : tight n j q ≤ envelope n j q := by
  let y := ampl j * coordinate n q
  have hy : 0 ≤ y := mul_nonneg (ampl_pos j).le (x_nn n q)
  by_cases hu : y ≤ 1
  · have h : y ≤ sqrt y := by
      rw [Real.le_sqrt hy hy,sq]
      exact mul_le_of_le_one_right hy hu
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left h (by norm_num))
  have h := Real.one_le_sqrt.mpr (le_of_not_ge hu)
  exact (min_le_left _ _).trans (le_min le_rfl (by change 2 ≤ 2 * sqrt y;linarith))

lemma saving (hx : coordinate n q ≤ T) (j : ℕ) :
    tight n j q ≤ sqrt (ampl j * T) * envelope n j q := by
  let y := ampl j * coordinate n q
  have hy : 0 ≤ y := mul_nonneg (ampl_pos j).le (x_nn n q)
  have ht : y ≤ ampl j * T := mul_le_mul_of_nonneg_left hx (ampl_pos j).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) (env_nn n j q))
  by_cases hu : y ≤ 1
  · have he : envelope n j q = 2 * sqrt y := min_eq_right (by
      have h : sqrt y ≤ 1 := (Real.sqrt_le_sqrt hu).trans (by simp)
      change 2 * sqrt y ≤ 2
      linarith)
    rw [he,mul_left_comm,Real.mul_self_sqrt hy]
    exact min_le_right _ _
  exact (comparison n j q).trans (le_mul_of_one_le_left (env_nn n j q)
    (Real.one_le_sqrt.mpr (le_of_not_ge hu)))

#print axioms comparison
#print axioms saving

end ZwsAudit.Cube
end
