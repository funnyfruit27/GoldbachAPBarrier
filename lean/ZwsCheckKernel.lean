import ZwsCheckWaves

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! The signed finite extrapolation is exact on monomials through order r.
The first omitted monomial gives the sharp uniform bound on the whole tail. -/

def half (i : ℕ) : ℝ := (1/2:ℝ)^i

theorem half_pos (i : ℕ) : 0 < half i := by unfold half; positivity

theorem half_succ (i : ℕ) : half (i+1) ≤ 1/2 := by
  calc
    _ ≤ (1/2:ℝ)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := pow_one _

theorem den (i : ℕ) : 0 < 1 - half (i+1) := by linarith only [half_succ i]

theorem half_add (i j : ℕ) : half (i+j) = half i * half j := by exact pow_add _ _ _

def kernel : ℕ → ℕ → ℝ
| 0, _ => 1
| i+1, d => kernel i d * ((half (i+1) - half d) / (1 - half (i+1)))

theorem kernel_zero (r : ℕ) : kernel r 0 = (-1:ℝ)^r := by
  induction r with
  | zero => simp [kernel]
  | succ r h =>
    have v : half 0 = 1 := pow_zero _
    have e₁ : (half (r+1)-half 0)/(1-half (r+1)) = -1 := by
      rw [v,div_eq_iff (den r).ne']
      ring
    rw [kernel,h,e₁,pow_succ]

theorem kills (h : 1 ≤ d) (u : d ≤ r) : kernel r d = 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le u with e₁|e₁
    · rw [e₁,kernel,sub_self,zero_div,mul_zero]
    · rw [kernel,ih (by omega),zero_mul]

theorem kernel_nonneg (h : 1 ≤ d) (r : ℕ) : 0 ≤ kernel r d := by
  induction r with
  | zero => simp [kernel]
  | succ r ih =>
    by_cases u : d ≤ r+1
    · rw [kills h u]
    rw [kernel]
    exact mul_nonneg ih (div_nonneg (sub_nonneg.mpr
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) (by omega))) (den r).le)

theorem adjacent (r i : ℕ) :
    kernel r (r+2+i) * (1 - half (1+i)) =
      kernel r (r+1+i) * (1-half (r+1+i)) := by
  induction r generalizing i with
  | zero => simp [kernel]
  | succ r ih =>
    have w := ih (i+1)
    rw [show r+2+(i+1)=r+1+2+i by omega,
        show r+1+(i+1)=r+1+1+i by omega] at w
    have e₁ : half (r+1+2+i) = half (r+1)*half (1+(i+1)) := by
      rw [←half_add]; congr 1; omega
    have e₂ : half (r+1+1+i) = half (r+1)*half (1+i) := by
      rw [←half_add]; congr 1; omega
    rw [kernel,kernel]
    have v : 1-half (r+1) ≠ 0 := (den r).ne'
    field_simp
    linear_combination half (r+1)*(1-half (1+i))*w
      - kernel r (r+1+2+i)*(1-half (1+i))*e₁
      + kernel r (r+1+1+i)*(1-half (r+1+1+i))*e₂

def triangular : ℕ → ℕ
| 0 => 0
| r+1 => triangular r + (r+1)

theorem triangle_twice (r : ℕ) : 2*triangular r = r*(r+1) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [triangular,mul_add,ih]
    ring

theorem leading (r : ℕ) : kernel r (r+1) = half (triangular r) := by
  induction r with
  | zero => simp [kernel,triangular,half]
  | succ r ih =>
    have w := adjacent r 0
    simp only [Nat.add_zero] at w
    rw [kernel,triangular,half_add (triangular r) (r+1),←ih]
    have l : half (r+1+1)=half (r+1)*half 1 := half_add _ _
    have v : 1-half (r+1) ≠ 0 := (den r).ne'
    field_simp
    linear_combination half (r+1)*w - kernel r (r+2)*l

theorem ratio_le (r i : ℕ) :
    kernel r (r+2+i) ≤ 2 * kernel r (r+1+i) := by
  have a₁ := half_succ i
  rw [Nat.add_comm i 1] at a₁
  have u := mul_nonneg (kernel_nonneg (by omega : 1 ≤ r+1+i) r) (half_pos (r+1+i)).le
  have v := mul_le_mul_of_nonneg_left a₁ (kernel_nonneg (by omega : 1 ≤ r+2+i) r)
  linarith only [u,v,adjacent r i]

def radius (r : ℕ) (t : ℝ) := half (triangular r) * t^(r+1)

theorem sharp (r : ℕ) (h : 1 ≤ d) (a₀ : 0 ≤ t) (a₁ : t ≤ 1/2) :
    kernel r d * t^d ≤ radius r t := by
  by_cases v : d ≤ r
  · rw [kills h v,zero_mul]
    exact mul_nonneg (half_pos _).le (pow_nonneg a₀ _)
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show r+1≤d by omega)
  rw [hi]
  clear h v hi
  induction i with
  | zero => rw [Nat.add_zero,leading]; rfl
  | succ i ih =>
    have z := mul_le_mul (ratio_le r i) a₁ a₀
      (mul_nonneg (by norm_num) (kernel_nonneg (by omega) r))
    rw [show r+1+(i+1)=r+2+i by omega]
    rw [show t^(r+2+i)=t*t^(r+1+i) by rw [←pow_succ']; congr 1; omega]
    have w := mul_le_mul_of_nonneg_right z (pow_nonneg a₀ (r+1+i))
    linarith only [w,ih]

#print axioms leading
#print axioms sharp

end ZwsAudit.Nine
end
