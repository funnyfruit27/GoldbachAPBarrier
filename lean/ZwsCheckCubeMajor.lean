import ZwsCheckCubeEuler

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
open SpectralChen
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def item (n m j : ℕ) (T : ℝ) :=
  period j ^ 3 * sqrt (ampl j * T) * radProd (envelope n j) m
def allowance (n m : ℕ) (T : ℝ) := ∑ j ∈ range (n+2), item n m j T

lemma item_nn (n m j : ℕ) (T : ℝ) : 0 ≤ item n m j T :=
  mul_nonneg (mul_nonneg (pow_nonneg (period_pos j).le _) (Real.sqrt_nonneg _))
    (radProd_nonneg (env_nn n j) _)
lemma allowance_nn (n m : ℕ) (T : ℝ) : 0 ≤ allowance n m T :=
  sum_nonneg fun j _ => item_nn _ _ j _

theorem major {φ : ℝ → ℝ} (hf : Regular φ C) (hc : 0 ≤ C) (hn : 2 ≤ n)
    (hm : 1 < m) (hx : coordinate n m.minFac ≤ T) (x : ℝ) :
    |Wave.diff φ (Wave.lengths n m) x| ≤ C * allowance n m T := by
  obtain ⟨j,hj,S,hs⟩ := pivot hn m
  refine (selected_bound hf hs.sub hs.count n x).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hc
  refine (group_bound hs).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (saved hm hx j) (pow_nonneg (period_pos j).le 3)
  rw [← mul_assoc] at h1
  exact h1.trans (single_le_sum (fun j _ => item_nn n m j T) hj)

theorem marked {φ : ℝ → ℝ} (hf : Regular φ C) (hc : 0 ≤ C) (hn : 2 ≤ n)
    (hm : 1 < m) (hx : coordinate n m.minFac ≤ T) (x : ℝ) :
    |Hinge.mark n (fun t => φ (x-t)) m| ≤ C * allowance n m T := by
  have h := major hf hc hn hm hx x
  rw [Wave.diff_moebius _ _ (by omega : m ≠ 0)] at h
  exact h

#print axioms major
#print axioms marked

end ZwsAudit.Cube
end
