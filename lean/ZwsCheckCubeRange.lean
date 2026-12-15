import ZwsCheckCubeRejoin
import ZwsCheckShellSupport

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
open MeasureTheory
open ZwsAudit.Shell
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

open ZwsAudit.Quarter (heavy heavy_iff product_pos)

def hits (n m : ℕ) := (line n).filter fun r => r ∣ m

lemma hits_sub (hl : 0 < log n) (hm : room n m) :
    hits n m ⊆ heavy n m := by
  intro r hr
  obtain ⟨h,hd⟩ := mem_filter.mp hr
  obtain ⟨hp,hx,_,_⟩ := x_line hl h
  exact heavy_iff.mpr ⟨hp,hd,hm.2.2.ne',hx⟩

lemma hits_card (hl : 0 < log n) (hm : room n m) : (hits n m).card ≤ 4 := by
  refine (card_le_card (hits_sub hl hm)).trans ?_
  have h := sum_le_sum (s:=heavy n m) fun q hq => (heavy_iff.mp hq).2.2.2.le
  rw [sum_const,nsmul_eq_mul] at h
  have h1 := budget_products hl hm (by norm_num : (0:ℝ) < 1/4)
  have h2 := coordinate_nonneg hl (product_pos n m 0)
  suffices ((heavy n m).card:ℝ) ≤ 4 by exact_mod_cast this
  linarith only [h,h1,h2]

lemma active_bound (hl : 0 < log n) (hm : room n m) (hc : 0 ≤ C)
    (h : ∀ r, |psi n (endA n r) (endB n r) m| ≤ C) :
    |∑ r ∈ line n, response n r m| ≤ 4 * C := by
  have he : (∑ r ∈ line n, response n r m) =
      ∑ r ∈ hits n m, psi n (endA n r) (endB n r) m := by rw [hits,sum_filter];rfl
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun r _ => h r)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hits_card hl hm) hc

lemma psi_small (hn : 2 ≤ n) (hm : 1 < m) (hx : coordinate n m.minFac ≤ T)
    (α β : ℝ) : |psi n α β m| ≤ cubic * allowance n m T :=
  marked profile_regular cubic_pos.le hn hm hx (α+2*gap)

lemma psi_bound (α β : ℝ) (hm : 0 < m) :
    |psi n α β m| ≤ (2:ℝ)^m.primeFactors.card := by
  have eq : psi n α β m = ∑ d ∈ m.divisors.filter Squarefree,
      mob d * cut n α β d := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro d hd he
    have h : ¬Squarefree d := fun h => he (mem_filter.mpr ⟨hd,h⟩)
    simp [mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ m.divisors.filter Squarefree, (1:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le d)).trans
        (profile_bound (α+2*gap-coordinate n d))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_sf hm
#print axioms hits_card
#print axioms active_bound
#print axioms psi_small
#print axioms psi_bound

end ZwsAudit.Cube
end
