import ZwsCheckMirrorTail

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

def slice (n M : ℕ) (f : ℕ → ℂ) (q : ℕ) :=
  if q ∈ Icc 1 M then part n f (1 / (q * ((n:ℝ)/M))) else 0
def partialModel (n M : ℕ) (f : ℕ → ℂ) : ℝ :=
  ∑ q ∈ Icc 1 M, singularTermBinary q n * part n f (1 / (q * ((n:ℝ)/M)))

theorem height_bounds (hM : 1 ≤ M) (hn : 2*(M:ℝ)^2 ≤ n) (hq : 1 ≤ q) :
    0 < 1 / (q * ((n:ℝ)/M)) ∧ 1 / (q * ((n:ℝ)/M)) ≤ (1:ℝ)/2 := by
  obtain ⟨a,b⟩ := shape hM hn
  have q₀ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have e : (2:ℝ) ≤ (q:ℝ) * (n/M) :=
    le_trans (show (2:ℝ) ≤ (n:ℝ)/M by linarith)
      (le_mul_of_one_le_left (by linarith) q₀)
  exact ⟨one_div_pos.mpr (by linarith),one_div_le_one_div_of_le (by norm_num) e⟩

theorem slice_bounds (hM : 1 ≤ M) (hn : 2*(M:ℝ)^2 ≤ n) (f : ℕ → ℂ) (q : ℕ) :
    0 ≤ slice n M f q ∧ slice n M f q ≤ power n f := by
  unfold slice
  split
  · rename_i v
    obtain ⟨a,b⟩ := height_bounds hM hn (mem_Icc.mp v).1
    exact part_bounds n f a.le b
  · exact ⟨le_rfl,power_nn ..⟩

/-- R controls the logarithmic moment. The *whole* major-arc cut M
is taken larger in proportion to the squared variation of the profile. -/
theorem truncated_error (h : f n = 0) (hR : 2 ≤ R) (r : R ≤ M) (hn : 2*(M:ℝ)^2 ≤ n)
    (u : variation n f ^2 * n * R ≤ power n f * M) {q : ℕ} (hq : 1 ≤ q) :
    |slice n M f q - power n f| ≤ power n f * ((1+Real.log q)/Real.log R) := by
  have a : 1≤M := by omega
  have v := slice_bounds a hn f q
  rw [abs_of_nonpos (sub_nonpos.mpr v.2),neg_sub]
  have p := power_nn n f
  have rr : 1 < (R:ℝ) := by exact_mod_cast hR
  have rp : 0 < (R:ℝ) := by linarith
  have m₀ : 0 < (M:ℝ) := by exact_mod_cast a
  by_cases w : q ≤ R
  · obtain ⟨ht,ht'⟩ := height_bounds a hn hq
    rw [slice,ite_eq_left (mem_Icc.mpr ⟨hq,w.trans r⟩)]
    refine (part_tail h ht ht').trans ?_
    calc
      _ = variation n f ^2 * n * q / (2*M) := by simp only [div_eq_mul_inv,mul_inv,inv_inv];ring
      _ ≤ power n f * ((q:ℝ)/R) := by
        rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) rp]
        linarith only [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg q),
          show 0≤power n f * M * q by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_piece hq w hR) p
  have cmp := Real.log_le_log rp (show (R:ℝ) ≤ q by exact_mod_cast (by omega : R≤q))
  have f₁ : 1 ≤ (1+Real.log q)/Real.log R := (one_le_div (Real.log_pos rr)).mpr (by linarith)
  exact (sub_le_self _ v.1).trans (le_mul_of_one_le_right p f₁)

#print axioms truncated_error

end ZwsAudit.Mirror
end
