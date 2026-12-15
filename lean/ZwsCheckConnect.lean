import ZwsCheckEuler
import ZwsCheckFull
import ZwsCheckColumn

noncomputable section
open SpectralChen Finset Filter
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Windows
variable {N X m n p j r A M J : ℕ} {t x y : ℝ}

open LixiangAnalyticNumberTheory.AdditiveNumberTheory

theorem column_bound (m : ℕ) :
    column m ≤ ∑ n ∈ Ioc 0 (2*m), |weighted n m -
      goldbachBinarySingularSeries n*((segment n m).card:ℝ)| := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun n => Even n) _) (fun _ _ _ => abs_nonneg _))
  unfold column
  refine sum_le_sum fun n v => ?_
  obtain ⟨a₁,a₂⟩ := mem_filter.mp v
  rw [disc_eq,same_series (mem_Ioc.mp a₁).1 a₂]
  exact div_le_self (abs_nonneg _) (singularSeries_lower n)

theorem unconditional : Columns := by
  intro a
  obtain ⟨C,c,w⟩ := (full_mean (a+1)).exists_pos
  filter_upwards [w, Sampling.log_nat_top.eventually (eventually_ge_atTop C)] with m v h
  have l : 0 < Real.log m := c.trans_le h
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _),
    Real.norm_of_nonneg (by positivity)] at v
  have h₀ := (column_bound m).trans v
  have z : C * ((m:ℝ)^2 / Real.log m ^ (a+1)) ≤ (m:ℝ)^2 / Real.log m ^ a := by
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (m:ℝ)^2 / Real.log m^(a+1))).trans_eq ?_
    rw [pow_succ]
    field_simp
    rw [pow_succ]
    ring
  exact (le_div_iff₀ (by positivity)).mp (h₀.trans z)

theorem cutoff_count (a b : ℕ) :
    ∀ᶠ X : ℕ in atTop, ((exceptional X b).card:ℝ) ≤ X / Real.log X ^ a :=
  all_cutoffs unconditional a b

#print axioms column_bound
#print axioms unconditional
#print axioms cutoff_count

end ZwsAudit.Windows
end
