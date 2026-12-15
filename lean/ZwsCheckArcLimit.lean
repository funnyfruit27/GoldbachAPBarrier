import ZwsCheckArcForced

noncomputable section
open SpectralChen Finset Filter LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Arc
open ZwsAudit.Windows
variable {N X m n p q j r A M J Y : ℕ} {t x y : ℝ}

variable {ε : ℝ} {B : ℕ}

def denom (B n : ℕ) := ⌈Real.log n ^ B⌉₊

theorem denom_bounds (l : 2 ≤ Real.log n) (B : ℕ) :
    Real.log n ^ B ≤ denom B n ∧ (denom B n:ℝ) ≤ Real.log n ^ (B+1) := by
  have h := one_le_pow₀ (by linarith : 1 ≤ Real.log n) (n:=B)
  have t := Nat.ceil_lt_add_one (zero_le_one.trans h)
  refine ⟨Nat.le_ceil _,?_⟩
  rw [pow_succ]
  unfold denom
  linarith only [t,h,mul_le_mul_of_nonneg_left l (zero_le_one.trans h)]

theorem barrier (d : 3*n ≤ 5*X)
    (v : ‖Residual n X M‖ ≤ 1/100 * singularSeries n * n) :
    (minor X n M n).re < -(19/100) * singularSeries n * n := by
  have t := singularSeries_pos n
  have g := (Complex.re_le_norm _).trans v
  rw [Residual,Complex.add_re,Complex.ofReal_re,target] at g
  have h : 3*(n:ℝ) ≤ 5*X := by exact_mod_cast d
  linarith only [g,t,mul_le_mul_of_nonneg_left h t.le]

theorem all_negative :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    Even n → centralMass n ≤ threshold n →
    ∀ X : ℕ, 3*n ≤ 5*X → 8*X ≤ 5*n →
      (minor X n (denom B n) n).re < -(19/100) * singularSeries n * n := by
  filter_upwards [forced_minor (by norm_num : (0:ℝ)<1/100)] with B step
  filter_upwards [step (B+1),Sampling.log_nat_top.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (1:ℕ)] with n h l a ev m X u v
  obtain ⟨p,q⟩ := denom_bounds l B
  exact barrier u (h ev m _ p q X (by omega) v)

theorem one_cut_suffices :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      (∃ X : ℕ, 3*n ≤ 5*X ∧ 8*X ≤ 5*n ∧
        -(19/100) * singularSeries n * n ≤ (minor X n (denom B n) n).re) →
      threshold n < centralMass n := by
  filter_upwards [all_negative] with B h
  filter_upwards [h] with n h ev g
  obtain ⟨X,a,b,t⟩ := g
  exact lt_of_not_ge fun w => t.not_gt (h ev w X a b)

theorem endpoint :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
    centralMass n ≤ threshold n →
    (minor (5*n/8) n (denom B n) n).re < -(23/100) * singularSeries n * n := by
  filter_upwards [forced_minor (by norm_num : (0:ℝ)<1/100)] with B step
  filter_upwards [step (B+1),Sampling.log_nat_top.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (200:ℕ)] with n h l a ev m
  obtain ⟨p,q⟩ := denom_bounds l B
  have g := (Complex.re_le_norm _).trans (h ev m _ p q (5*n/8) (by omega) (by omega))
  rw [Residual,Complex.add_re,Complex.ofReal_re,target] at g
  have t := singularSeries_pos n
  have y : 31*(n:ℝ) < 50*(↑(5*n/8:ℕ):ℝ)+25 := by
    exact_mod_cast (show 31*n < 50*(5*n/8)+25 by omega)
  linarith only [g,mul_lt_mul_of_pos_left y t]

#print axioms all_negative
#print axioms one_cut_suffices
#print axioms endpoint

end ZwsAudit.Arc
end
