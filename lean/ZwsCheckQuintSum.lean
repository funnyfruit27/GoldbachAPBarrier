import ZwsCheckQuintRoot
import ZwsCheckDivisorAbel

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quint
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem parcel_sum (hZ : 0 ≤ Z) :
    ∑ d ∈ Icc 1 ⌊Z⌋₊, quarter (Z/d)^3 ≤ 4*Z := by
  rw [Divisor.shift_sum]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∑ d ∈ range ⌊Z⌋₊,
        4 * quarter Z ^ 3 * (quarter ((↑(d+1:ℕ)):ℝ) - quarter d) := by
        apply sum_le_sum
        intro d _
        simpa only [Nat.cast_add,Nat.cast_one] using parcel d hZ
    _ = 4 * quarter Z ^ 3 * quarter ⌊Z⌋₊ := by
        rw [← mul_sum, sum_range_sub (fun d : ℕ => quarter (d:ℝ))]
        simp [quarter]
    _ ≤ 4 * quarter Z ^ 3 * quarter Z :=
        mul_le_mul_of_nonneg_left (q_mono (Nat.floor_le hZ))
          (mul_nonneg (by norm_num) (pow_nonneg (q_nn _) _))
    _ = 4 * Z := by rw [mul_assoc,← pow_succ,q_four hZ]

#print axioms parcel_sum

end ZwsAudit.Quint
end
