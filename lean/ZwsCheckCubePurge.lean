import ZwsCheckCubeRepeat
import ZwsCheckCubeChoose

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open ZwsAudit.Shell
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def clear (n : ℕ) (T : ℝ) :=
  (field n).filter fun p => clean n T (n-p)
def strict (n : ℕ) (T : ℝ) :=
  (clear n T).filter fun p => Squarefree (n-p)
def coarse (n : ℕ) (T : ℝ) :=
  ∑ p ∈ strict n T, five n p

lemma strict_iff : p ∈ strict n T ↔ p ∈ field n ∧ clean n T (n-p) ∧ Squarefree (n-p) := by
  simp only [strict,clear,mem_filter,and_assoc]

lemma partition_cost (n : ℕ) (T : ℝ) :
    |net n - coarse n T| ≤
    drift n ((field n).filter fun p => ¬clean n T (n-p)) +
    drift n ((clear n T).filter fun p => ¬Squarefree (n-p)) := by
  let U := (field n).filter fun p => ¬clean n T (n-p)
  let V := (clear n T).filter fun p => ¬Squarefree (n-p)
  have he : net n = (∑ p ∈ clear n T, five n p) + ∑ p ∈ U, five n p :=
    (sum_filter_add_sum_filter_not (field n) (fun p => clean n T (n-p)) (five n)).symm
  have hf : (∑ p ∈ clear n T, five n p) = coarse n T + ∑ p ∈ V, five n p :=
    (sum_filter_add_sum_filter_not (clear n T) (fun p => Squarefree (n-p)) (five n)).symm
  have hv : net n - coarse n T = (∑ p ∈ U, five n p) + ∑ p ∈ V, five n p := by rw [he,hf];ring
  rw [hv]
  exact (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))

def Accurate (T : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Even n → |net n - coarse n T| ≤ 1/1000 * bench n

theorem compact_support :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ T : ℝ, 0 < T → T ≤ δ → Accurate T := by
  obtain ⟨δ,hd,hd',he⟩ := shave
  refine ⟨δ,hd,hd',fun T ht hu => ?_⟩
  filter_upwards [he,repeated ht (hu.trans hd'),eventually_ge_atTop 72] with n h1 h2 hn ev
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h3 := h1 ev ((field n).filter fun p => ¬clean n T (n-p)) (filter_subset _ _)
    (fun p hp hx => (mem_filter.mp hp).2
      (lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn1 hu) hx))
  have h4 := h2 ev ((clear n T).filter fun p => ¬Squarefree (n-p))
    ((filter_subset _ _).trans (filter_subset _ _)) fun p hp =>
      ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  exact (partition_cost n T).trans ((add_le_add h3 h4).trans_eq (by ring))

#print axioms strict_iff
#print axioms partition_cost
#print axioms compact_support

end ZwsAudit.Cube
end
