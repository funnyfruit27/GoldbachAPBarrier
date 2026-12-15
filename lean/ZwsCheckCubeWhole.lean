import ZwsCheckCubeHenriot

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

def whole (n : ℕ) (T : ℝ) :=
  log n * ∑ m ∈ Ico 2 n, Λ (n-m) * allowance n m T

lemma whole_eq (n : ℕ) (T : ℝ) :
    whole n T = ∑ j ∈ range (n+2), period j ^ 3 * sqrt (ampl j * T) * cost n j := by
  unfold whole allowance item cost
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun m _ => ?_
  ring

theorem total :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      ∀ T : ℝ, whole n T ≤ C * sqrt T * sigma n * n := by
  obtain ⟨D,hD,hd⟩ := radial
  refine ⟨4*D,by positivity,?_⟩
  filter_upwards [hd,eventually_ge_atTop 2] with n h hn ev T
  have hs : 0 ≤ sigma n := zero_le_one.trans (sigma_ge hn ev)
  rw [whole_eq]
  calc
    _ ≤ ∑ j ∈ range (n+2), (sqrt 2)⁻¹ ^ j * (D * sqrt T * sigma n * n) := by
      refine sum_le_sum fun j _ => ?_
      refine (mul_le_mul_of_nonneg_left (h ev j)
        (mul_nonneg (pow_nonneg (period_pos j).le 3) (sqrt_nonneg _))).trans_eq ?_
      linear_combination (D * sigma n * n) * per_level j T
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (level_sum _) (by positivity :
        0 ≤ D * sqrt T * sigma n * n)).trans_eq (by ring)

#print axioms whole_eq
#print axioms total

end ZwsAudit.Cube
end
