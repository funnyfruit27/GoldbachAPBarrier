import ZwsCheckMarkedCorners

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {f : ℕ → ℕ → ℝ}

lemma corner_bound (hf : admissible f) (h : Edges n a b Q L T) (M K : ℕ) :
    |∑ e ∈ Icc 2 (Nat.sqrt Q), ∑ d ∈ Icc 2 (Nat.sqrt Q), cell n a b Q M K f e d| ≤
      Q^2 * T := by
  let S := Icc 2 (Nat.sqrt Q)
  have hs : S.card ≤ Nat.sqrt Q := by unfold S;rw [Nat.card_Icc];omega
  have ht := h.nonneg
  have hu : (S.card:ℝ) * S.card ≤ Q := by
    exact_mod_cast (Nat.mul_le_mul hs hs).trans (Nat.sqrt_le Q)
  calc
    _ ≤ ∑ _ ∈ S, ∑ _ ∈ S, (Q:ℝ) * T := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun e he =>
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd => ?_))
      have hx := mem_Icc.mp he
      have hy := mem_Icc.mp hd
      have hh : e*d ≤ Q := (Nat.mul_le_mul hx.2 hy.2).trans (Nat.sqrt_le Q)
      have hh' : tau e * tau d ≤ Q := by
        unfold tau
        exact_mod_cast (Nat.mul_le_mul (Nat.card_divisors_le_self e) (Nat.card_divisors_le_self d)).trans hh
      rw [cell,abs_mul]
      exact mul_le_mul ((hf.norm _ _ _ _ _).trans hh') (h.interior e d hx.1 hy.1 hh)
        (abs_nonneg _) (Nat.cast_nonneg _)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (Q:ℝ)*T)).trans_eq (by ring)

lemma axis_left (hf : admissible f) (h : Edges n a b Q L T) (M K : ℕ) :
    |∑ e ∈ Icc 2 (Nat.sqrt Q), cell n a b Q M K f e 1| ≤
      (Nat.sqrt Q:ℝ)*envelope n ^ 2 * L := by
  refine axis_fee h fun e he => ?_
  have hs := mem_Icc.mp he
  have hh : |table Q M K f e 1| ≤ tau e := by
    simpa [tau] using hf.norm Q M K e 1
  rw [cell,abs_mul]
  exact mul_le_mul hh (h.left e (mem_Icc.mpr ⟨hs.1,hs.2.trans (root_le _)⟩))
    (abs_nonneg _) (tau_nn _)

lemma axis_right (hf : admissible f) (h : Edges n a b Q L T) (M K : ℕ) :
    |∑ d ∈ Icc 2 (Nat.sqrt Q), cell n a b Q M K f 1 d| ≤
      (Nat.sqrt Q:ℝ)*envelope n ^ 2 * L := by
  refine axis_fee h fun d hd => ?_
  have hs := mem_Icc.mp hd
  have hh : |table Q M K f 1 d| ≤ tau d := by
    simpa [tau] using hf.norm Q M K 1 d
  rw [cell,abs_mul]
  exact mul_le_mul hh (h.right d (mem_Icc.mpr ⟨hs.1,hs.2.trans (root_le _)⟩))
    (abs_nonneg _) (tau_nn _)

def charges (n Q : ℕ) (L T : ℝ) :=
  L + (2 * ((Nat.sqrt Q:ℝ)*envelope n ^ 2 * L) + Q ^ 2 * T)

theorem rectangular (hf : admissible f) (h : Edges n a b Q L T) (M K : ℕ) :
    |errorAt n a b - approximation n a b Q M K f| ≤ charges n Q L T := by
  rw [charges]
  refine (abs_sub_le _ (bothAt n a b Q 1 1) _).trans (add_le_add h.center ?_)
  rw [abs_sub_comm,center_out hf h.positive,two_mul]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add (axis_right hf h M K) (axis_left hf h M K)))
    (corner_bound hf h M K))

#print axioms corner_bound
#print axioms rectangular

end ZwsAudit.Marked
end
