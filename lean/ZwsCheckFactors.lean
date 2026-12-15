import ZwsCheckSupply

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}
open SpectralChen.Sampling
variable {X i s : ℕ}
/-! Take r between X^0.41 and sqrt X. Its harmonic mass has a uniform lower bound. -/

def lo : ℝ := 41/100
def hi : ℝ := 1/2
def factors (X : ℕ) := takePrimes X hi \ takePrimes X lo

theorem factor_spec (z : r∈factors X) :
    r.Prime ∧ (X:ℝ)^lo < r ∧ (r:ℝ) ≤ (X:ℝ)^hi := by
  obtain ⟨u,v⟩ := mem_sdiff.mp z
  obtain ⟨b₁,h,w⟩ := (mem_primesTo (by positivity)).mp u
  have k₀ : (X:ℝ)^lo < r := by
    by_contra! f
    exact v ((mem_primesTo (by positivity)).mpr ⟨f,h,w⟩)
  exact ⟨h,k₀,b₁⟩

theorem factor_sum (hn : 1 < X) :
    (∑ r ∈ factors X, bias r) = accum X 1 ((X:ℝ)^hi) - accum X 1 ((X:ℝ)^lo) := by
  have h : 1 ≤ (X:ℝ) := by exact_mod_cast (le_of_lt hn)
  have z : takePrimes X lo ⊆ takePrimes X hi :=
    primesTo_mono X 1 (Real.rpow_le_rpow_of_exponent_le h (by norm_num [lo,hi]))
  exact sum_sdiff_eq_sub z

theorem factor_limit :
    Tendsto (fun X : ℕ => (∑ r ∈ factors X, bias r) / Real.log X) atTop (𝓝 (9/100:ℝ)) := by
  have h := (initial.cdf hi (by norm_num [hi])).sub (initial.cdf lo (by norm_num [lo]))
  rw [show (1:ℝ)*hi - 1*lo = 9/100 by norm_num [lo,hi]] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with X g
  simp only [factor_sum g,sub_div,height,Nat.cast_one,div_one]

theorem reciprocals : ∀ᶠ X : ℕ in atTop, (17:ℝ)/100 ≤ ∑ r ∈ factors X, 1/(r:ℝ) := by
  filter_upwards [eventually_gt_atTop 1,
    factor_limit.eventually (Ioi_mem_nhds (by norm_num : (17:ℝ)/200 < 9/100))] with X u h
  have x : 1 < (X:ℝ) := by exact_mod_cast u
  have a₁ : (∑ r ∈ factors X, bias r) / Real.log X ≤ (1/2) * ∑ r∈factors X, 1/(r:ℝ) := by
    rw [sum_div,mul_sum]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨z,_,y⟩ := factor_spec hr
    have z₀ : 0 < (r:ℝ) := by exact_mod_cast z.pos
    have j₀ := Real.log_le_log z₀ y
    rw [Real.log_rpow (by positivity), hi] at j₀
    unfold bias
    apply (div_le_iff₀ (Real.log_pos x)).mpr
    rw [div_le_iff₀ z₀]
    convert j₀ using 1
    field_simp
  have w : (17:ℝ)/200 < (∑ r ∈ factors X, bias r) / Real.log X := h
  linarith only [w,a₁]

theorem root_bound (z : r∈factors X) : r^2 ≤ X := by
  have p := (factor_spec z).2.2
  rw [hi,←Real.sqrt_eq_rpow] at p
  have h := pow_le_pow_left₀ (Nat.cast_nonneg r : (0:ℝ) ≤ r) p 2
  rw [Real.sq_sqrt (Nat.cast_nonneg X)] at h
  exact_mod_cast h

#print axioms reciprocals

end ZwsAudit
end
