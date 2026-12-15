import ZwsCheckDeck

noncomputable section
open SpectralChen Finset Filter
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Windows
variable {N X m n p j r A M J : ℕ} {t x y : ℝ}

/- A pointwise maximum is paid for by a consecutive run of large errors.
The cutoff may be chosen separately after seeing n. -/
def region (X : ℕ) := Icc (X/2) (3*X)
def average (X n : ℕ) := ∑ j ∈ region X, discrepancy n j

theorem avg_nonneg (X n : ℕ) : 0 ≤ average X n :=
  sum_nonneg (fun _ _ => abs_nonneg _)

theorem spreading (u : X ≤ n) (v : n ≤ 2*X) (b : n ≤ 2*m) (e : m ≤ n) :
    discrepancy n m ^ 2 ≤ 8 * cap n * average X n := by
  let D := discrepancy n m
  let H := ⌊D/(4*cap n)⌋₊
  let S := Icc m (m+H)
  have c := cap_pos n
  have d : 0 ≤ D := abs_nonneg _
  have h : (H:ℝ)*(4*cap n) ≤ D :=
    (le_div_iff₀ (by positivity : 0<4*cap n)).mp (Nat.floor_le (by positivity))
  have h' : D ≤ (H+1:ℝ)*(4*cap n) :=
    ((div_lt_iff₀ (by positivity : 0<4*cap n)).mp (Nat.lt_floor_add_one _)).le
  have l : H ≤ X := by
    have z := (disc_bounded n m).trans
      (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 2*X by exact_mod_cast v) c.le)
    have : (H:ℝ) ≤ X := by
      apply le_of_mul_le_mul_right _ c
      change D ≤ _ at z
      linarith only [z,h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) X) c.le]
    exact_mod_cast this
  have s : S ⊆ region X := by
    intro i hi
    have z := mem_Icc.mp hi
    exact mem_Icc.mpr (by omega)
  have g : (H+1:ℝ)*(D/2) ≤ average X n := by
    calc
      _ = ∑ _ ∈ S, D/2 := by
        have h₀ : S.card = H+1 := by unfold S; rw [Nat.card_Icc];omega
        rw [sum_const,h₀,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      _ ≤ ∑ i ∈ S, discrepancy n i := by
        refine sum_le_sum fun i hi => ?_
        have z := mem_Icc.mp hi
        have w := disc_lipschitz n z.1
        have t := mul_le_mul_of_nonneg_right
          (show ((i-m:ℕ):ℝ) ≤ H by exact_mod_cast (show i-m≤H by omega)) c.le
        change D ≤ _ at w
        linarith only [w,h,t]
      _ ≤ average X n := sum_le_sum_of_subset_of_nonneg s (fun i _ _ => abs_nonneg _)
  change D^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right h' d,mul_le_mul_of_nonneg_left g c.le]

theorem maximal (u : X ≤ n) (v : n ≤ 2*X) (m : ℕ) :
    discrepancy n m ^ 2 ≤ 8 * cap n * average X n := by
  by_cases h : 2*m<n
  · rw [discrepancy,seg_short h,sum_empty,abs_zero,zero_pow (by decide : 2≠0)]
    exact mul_nonneg (mul_nonneg (by norm_num) (cap_pos n).le) (avg_nonneg X n)
  by_cases g : m ≤ n
  · exact spreading u v (by omega) g
  have w : segment n m = segment n n := by
    ext p; rw [mem_seg,mem_seg];omega
  have d : discrepancy n m = discrepancy n n := by rw [discrepancy,discrepancy,w]
  rw [d]
  exact spreading u v (by omega) le_rfl

theorem cap_box (l : 1 ≤ Real.log X) (u : X ≤ n) (v : n ≤ 2*X) (y : 2 ≤ X) :
    cap n ≤ 5 * Real.log X ^ 2 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h₁ : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have a := Real.log_le_log h₁ (show (X:ℝ) ≤ n by exact_mod_cast u)
  have b := Real.log_le_log h (show (n:ℝ) ≤ (X:ℝ)^2 by
    exact_mod_cast v.trans (by nlinarith))
  rw [Real.log_pow] at b
  push_cast at b
  unfold cap
  nlinarith only [l,b,a, mul_nonneg (sub_nonneg.mpr b)
    (show 0 ≤ 2*Real.log X+Real.log n by linarith)]

#print axioms spreading
#print axioms maximal

end ZwsAudit.Windows
end
