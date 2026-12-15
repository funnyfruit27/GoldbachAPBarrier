import ZwsCheckGateRoof
import ZwsCheckGateVolumes
import ZwsCheckGateFirst
import ZwsCheckGateSecond

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Gate
set_option exponentiation.threshold 12000
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem limit3 :
    6^3 * calcBound 2 (1/2) (7) / Nat.factorial 3 < 689/1000 := by
  have hh : (0:ℝ) ≤ 1/2 := by norm_num
  rw [calcBound,power2_2 _ hh,power1_2 _ hh,power0_2 _ hh]
  norm_num [Nat.factorial]

theorem limit4 :
    6^4 * calcBound 3 (1/3) (9/2) / Nat.factorial 4 < 75/1000 := by
  have hh : (0:ℝ) ≤ 1/3 := by norm_num
  rw [calcBound,power2_3 _ hh,power1_3 _ hh,power0_3 _ hh]
  norm_num [Nat.factorial]

theorem limit5 :
    6^5 * calcBound 4 (1/6) (12/5) / Nat.factorial 5 < 875/1000000 := by
  have hh : (0:ℝ) ≤ 1/6 := by norm_num
  rw [calcBound,power2_4 _ hh,power1_4 _ hh,power0_4 _ hh]
  norm_num [Nat.factorial]

#print axioms limit3
#print axioms limit4
#print axioms limit5

end ZwsAudit.Gate
end
