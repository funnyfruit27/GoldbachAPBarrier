import ZwsCheckArcMain

noncomputable section
open SpectralChen Finset Filter LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Arc
open ZwsAudit.Windows
variable {N X m n p q j r A M J Y : ℕ} {t x y : ℝ}

theorem central_window (a : 1 ≤ n) (x : 8*X ≤ 5*n) : segment n X ⊆ central n := by
  intro p hp
  obtain ⟨u,v,w,t⟩ := mem_seg.mp hp
  have hn : 0 < (n:ℝ) := by exact_mod_cast a
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨u,by omega⟩,?_⟩
  have l : 3*(n:ℝ) ≤ 8*p := by exact_mod_cast (show 3*n ≤ 8*p by omega)
  have h : 8*(p:ℝ) ≤ 5*n := by exact_mod_cast (show 8*p ≤ 5*n by omega)
  exact ⟨(le_div_iff₀ hn).mpr (by linarith),(div_le_iff₀ hn).mpr (by linarith)⟩

theorem exact_length (a : X < n) (d : n ≤ 2*X) :
    ((segment n X).card:ℝ) = 2*(X:ℝ)+1-n := by
  have h : segment n X = Icc (n-X) X := by
    ext p; rw [mem_seg, mem_Icc];omega
  rw [h,Nat.card_Icc,eq_sub_iff_add_eq]
  exact_mod_cast (show (X+1-(n-X))+n = 2*X+1 by omega)

theorem central_bound (a : 1≤n) (x : 8*X ≤ 5*n) :
    0 ≤ weighted n X ∧ weighted n X ≤ centralMass n*n + leakage n := by
  have b := actual_cost a (seg_row n X)
  have z : 0 ≤ ∑ i ∈ segment n X, actual n i := sum_nonneg fun _ _ => (actual_le ..).1
  have f : ∑ i ∈ segment n X, actual n i ≤ centralMass n*n := by
    rw [centralMass,div_mul_cancel₀ _ (by exact_mod_cast (by omega : n≠0))]
    refine le_trans (b := ∑ i ∈ segment n X, theta i*theta (n-i)) ?_
      (sum_le_sum_of_subset_of_nonneg (central_window a x)
        (fun i _ _ => mul_nonneg (prime_bounds _).1 (prime_bounds _).1))
    refine sum_le_sum fun i _ => ?_
    unfold actual
    split
    · exact mul_nonneg (prime_bounds _).1 (prime_bounds _).1
    · exact le_rfl
  unfold weighted
  exact ⟨z.trans (sub_nonneg.mp b.1),by linarith only [b.2,f]⟩

theorem threshold_bound (l : 2 ≤ Real.log n) :
    threshold n ≤ singularSeries n / (2*Real.log n^2) := by
  have v := kp n
  have t := singularSeries_pos n
  have e : 0 < Real.log n := by linarith
  have k₁ : ((⌊Real.log n ^ 2⌋₊:ℕ):ℝ) ≤ k n := by exact_mod_cast (le_max_right _ _)
  have h : Real.log n^2 ≤ 2*(k n:ℝ) := by
    have p : (1:ℝ) ≤ k n := by exact_mod_cast (le_max_left _ _)
    linarith only [Nat.lt_floor_add_one (Real.log n^2),k₁,p]
  unfold threshold
  rw [sigma_eq,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h t.le,
    mul_le_mul_of_nonneg_right mass_upper (mul_nonneg t.le (sq_nonneg (Real.log n))),
    mul_pos v t]

theorem small_coeff :
    ∀ᶠ n : ℕ in atTop, ∀ X : ℕ, 8*X ≤ 5*n → centralMass n ≤ threshold n →
    ‖(weighted n X:ℂ)‖ ≤ singularSeries n*n/Real.log n^2 := by
  filter_upwards [leakage_small 3,Sampling.log_nat_top.eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (1:ℕ)] with n h l a X v s
  obtain ⟨p,q⟩ := central_bound a v
  have b := mul_le_mul_of_nonneg_right (s.trans (threshold_bound l)) (Nat.cast_nonneg n)
  have e : 0 < Real.log n := by linarith
  have t := singularSeries_pos n
  have r : leakage n ≤ singularSeries n / (2*Real.log n^2)*n := by
    calc
      _ ≤ (n:ℝ)/Real.log n^3 := h
      _ ≤ singularSeries n*n/(2*Real.log n^2) :=
        div_le_div₀ (by positivity) (le_mul_of_one_le_left (by positivity) (singularSeries_lower n))
          (by positivity) (by rw [pow_succ];nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg (Real.log n))])
      _ = _ := by ring
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
  exact q.trans ((add_le_add b r).trans_eq (by ring))

#print axioms central_window
#print axioms exact_length
#print axioms small_coeff

end ZwsAudit.Arc
end
