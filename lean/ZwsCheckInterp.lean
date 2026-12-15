import ZwsCheckDiag
import ZwsCheckKernel

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! r+1 samples at t,t/2,...,t/2^r. No sample at the prime endpoint. -/
def evalAt : ℕ → (ℝ → ℝ) → ℝ → ℝ
| 0, f, t => f t
| i+1, f, t =>
    (evalAt i f (t/2) - half (i+1)*evalAt i f t) / (1-half (i+1))

theorem uses_only (r : ℕ) (f g : ℝ → ℝ) (t : ℝ)
    (u : ∀ i : ℕ, i ≤ r → f (t*half i) = g (t*half i)) :
    evalAt r f t = evalAt r g t := by
  induction r generalizing t with
  | zero => simpa [half,evalAt] using u 0 le_rfl
  | succ r ih =>
    have v : ∀ i : ℕ, i ≤ r → f (t/2*half i) = g (t/2*half i) := by
      intro i hi
      convert u (i+1) (by omega) using 2 <;> rw [half_add] <;>
        simp only [half,pow_one] <;> ring
    rw [evalAt,evalAt,ih _ v,ih t (fun i h => u i (by omega))]

def corrAt (N : ℕ) (z : ℝ) := corr N z z / z^2

theorem samples (n : 1024 ≤ N) (r : ℕ) (a₀ : 0 < t) :
    evalAt r (value N) t = evalAt r (corrAt N) t := by
  apply uses_only
  intro i _
  have v := half_pos i
  rw [corrAt,←same_parameter n]
  field_simp

theorem eval_sum (r N : ℕ) (t : ℝ) :
    evalAt r (value N) t =
    ∑ m ∈ middle N, ((-1:ℝ)^r * kernel r (excessDegree N m)) *
      (pairKernel N m t * rawReflectedTerm N m) := by
  induction r generalizing t with
  | zero => simp [evalAt,kernel,value]
  | succ r ih =>
    rw [evalAt,ih,ih,mul_sum,←sum_sub_distrib,Finset.sum_div]
    refine sum_congr rfl fun m _ => ?_
    have z : pairKernel N m (t/2) = half (excessDegree N m)*pairKernel N m t := by
      unfold pairKernel half
      split
      · rw [←mul_pow]; congr 1; ring
      · ring
    rw [z,kernel,pow_succ]
    ring

theorem single_residual (n : 1024 ≤ N) (h : m ∈ center N) (j₀ : 1 ≤ r) (t : ℝ) :
    mirror N m - (-1:ℝ)^r * kernel r (excessDegree N m) *
      (pairKernel N m t * rawReflectedTerm N m) =
      (-1:ℝ)^r * (kernel r (excessDegree N m) *
        (pairKernel N m t * localLoss N m)) := by
  rw [mirror_exact n h]
  by_cases p₀ : m.Prime ∧ (N-m).Prime
  · have a₀ : clean N m := ⟨p₀.1.squarefree,p₀.2.squarefree⟩
    have a₁ : rawReflectedTerm N m = c*b := (true_pair n h p₀.1 p₀.2).1
    have a₂ : localLoss N m = 0 :=
      max_eq_right (neg_nonpos.mpr ((mul_nonneg c_pos.le b_pos.le).trans a₁.ge))
    rw [ite_eq_left p₀,pairKernel,ite_eq_left a₀,(degree_zero n h).mpr p₀,kernel_zero,
      ←mul_pow,neg_one_mul,neg_neg,one_pow,pow_zero,a₁,a₂]
    ring
  rw [ite_eq_right p₀]
  have d₀ := mt (degree_zero n h).mp p₀
  by_cases g : 2 ≤ excessDegree N m
  · rw [localLoss,max_eq_left (neg_nonneg.mpr (sign_tail n h g))]
    ring
  rw [kills (show 1 ≤ excessDegree N m by omega) (by omega : excessDegree N m ≤ r)]
  ring

def tailLoss (N r : ℕ) (t : ℝ) :=
  ∑ m ∈ middle N, kernel r (excessDegree N m) * (pairKernel N m t * localLoss N m)

theorem residual (n : 1024 ≤ N) (j₀ : 1 ≤ r) (t : ℝ) :
    both N - evalAt r (value N) t = (-1:ℝ)^r * tailLoss N r t := by
  rw [both,eval_sum,tailLoss,←sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i h => single_residual n (mem_filter.mp h).1 j₀ t

#print axioms samples
#print axioms residual

end ZwsAudit.Nine
end
