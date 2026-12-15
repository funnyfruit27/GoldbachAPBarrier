import ZwsCheckGap
import ZwsCheckCoupon
import ZwsCheckInterp

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! Three positive sample points. The second divided difference skips the
zero quadratic coefficient. All remaining contributions have the right sign. -/

def blend (f : ℝ → ℝ) (t : ℝ) :=
  (16 * f (t/4) - 10 * f (t/2) + f t) / 7

def lower (N : ℕ) (t : ℝ) := blend (corrAt N) t
def upper (N : ℕ) (t : ℝ) := 2 * corrAt N (t/2) - corrAt N t

theorem blended (n : 1024 ≤ N) (a₀ : 0 < t) :
    lower N t = ∑ m ∈ middle N,
      bottomWeight (excessDegree N m) * (pairKernel N m t * rawReflectedTerm N m) := by
  have eq : ∀ v : ℝ, 0<v → corrAt N v = value N v := by
    intro v hv
    rw [corrAt,←same_parameter n]
    field_simp
  rw [lower,blend,eq _ (by positivity),eq _ (by positivity),eq t a₀]
  unfold value
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib,Finset.sum_div]
  refine sum_congr rfl fun m _ => ?_
  unfold bottomWeight pairKernel half
  split
  · rw [show t/4 = (1/2:ℝ)^2*t by ring,show t/2 = 1/2*t by ring,
        mul_pow,mul_pow,←pow_mul,Nat.mul_comm 2, pow_mul]
    ring
  · ring

theorem mask_control (n : 1024 ≤ N) (h : m ∈ center N)
    (a₀ : 0 < t) (a₁ : t ≤ 1/4) :
    let err := mirror N m - bottomWeight (excessDegree N m) *
      (pairKernel N m t * rawReflectedTerm N m)
    0 ≤ err ∧ err ≤ t^4/16 * localLoss N m := by
  have a₂ : 0 ≤ t^4/16 * localLoss N m := mul_nonneg (by positivity) (le_max_right ..)
  dsimp only
  rw [mirror_exact n h]
  by_cases u : m.Prime ∧ (N-m).Prime
  · have w : clean N m := ⟨u.1.squarefree,u.2.squarefree⟩
    have eq : bottomWeight 0 = 1 := by norm_num [bottomWeight,half]
    rw [ite_eq_left u,pairKernel,ite_eq_left w,(degree_zero n h).mpr u,eq,
      pow_zero,one_mul,one_mul,rawReflectedTerm,(true_pair n h u.1 u.2).1,sub_self]
    exact ⟨le_rfl,a₂⟩
  rw [ite_eq_right u,zero_sub]
  have b₀ := mt (degree_zero n h).mp u
  by_cases b₁ : excessDegree N m = 2
  · rw [quadratic_zero n h b₁,mul_zero,mul_zero,neg_zero]
    exact ⟨le_rfl,a₂⟩
  by_cases b₂ : excessDegree N m < 4
  · have z : bottomWeight (excessDegree N m) = 0 := by
      rcases (show excessDegree N m = 1 ∨ excessDegree N m = 3 by omega) with z|z <;>
        norm_num [z,bottomWeight,half]
    rw [z,zero_mul,neg_zero]
    exact ⟨le_rfl,a₂⟩
  have z : 0 ≤ -rawReflectedTerm N m := neg_nonneg.mpr (sign_tail n h (by omega))
  unfold pairKernel
  split
  · rw [←mul_neg,←mul_neg,←mul_assoc,localLoss,max_eq_left z]
    exact ⟨mul_nonneg (mul_nonneg (bottom_tail (by omega)).1 (pow_nonneg a₀.le _)) z,
       mul_le_mul_of_nonneg_right (bottom_sharp (by omega) a₀.le a₁) z⟩
  · rw [zero_mul,mul_zero,neg_zero]
    exact ⟨le_rfl,a₂⟩

theorem blend_bound (n : 1024 ≤ N) (a₀ : 0 < t) (a₁ : t ≤ 1/4) :
    lower N t ≤ both N ∧ both N - lower N t ≤ t^4/16 * negativeMass N := by
  rw [blended n a₀,both,negativeMass,←sum_sub_distrib,mul_sum]
  exact ⟨sum_le_sum (fun _ h => sub_nonneg.mp (mask_control n (mem_filter.mp h).1 a₀ a₁).1),
    sum_le_sum (fun _ h => (mask_control n (mem_filter.mp h).1 a₀ a₁).2)⟩

theorem original_of_three
    (w : ∀ᶠ N : ℕ in atTop, Even N → LocalGRH N →
      ∃ t : ℝ, 0<t ∧ t≤1/4 ∧ priceBudget N < 2 * lower N t) : Original := by
  apply original_of_bidirectional_bound
  filter_upwards [w,eventually_ge_atTop 1024] with N u n
  intro ev g
  obtain ⟨t,a₀,a₁,z⟩ := u ev g
  exact z.trans_le (mul_le_mul_of_nonneg_left (blend_bound n a₀ a₁).1 (by norm_num))

#print axioms blended
#print axioms mask_control
#print axioms blend_bound
#print axioms original_of_three

end ZwsAudit.Nine
end
