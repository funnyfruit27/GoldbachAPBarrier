import ZwsCheckSliceCut

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace ZwsAudit.Slice
open PrimeSimplex
variable {k m x q n d j a b : ℕ} {δ α β ε c C t : ℝ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}

/- Quantile boxes use precisely the Jacobian and projection of
   PrimeSimplex.dataMap, now with a test depending on the entire tuple. -/
def measured (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) (α : ℝ) (F : (Fin k → ℝ) → ℝ)
    (u : Fin k → ℝ) :=
  ∑ p ∈ active P x, (box x p).indicator (fun _ => ave P x α F p * dataValue P x p) u

def normSum (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) (α : ℝ) (F : (Fin k → ℝ) → ℝ) :=
  ((∑ v ∈ cut P x α, F (coords (base v) (num v))) / (k+1).factorial) / Z x

theorem measured_eq (hx : 2 ≤ x) (u : Fin k → ℝ) :
    measured P x α F u = ave P x α F (vector x u) * dataMap P x u := by
  by_cases hu : u ∈ cube k
  · rw [data_value _ hx hu]
    obtain ⟨hp,hr,hb⟩ := vector_spec hx hu
    unfold measured
    rw [sum_eq_single (vector x u)]
    · exact Set.indicator_of_mem hb _
    · intro p _ hn
      apply Set.indicator_of_notMem
      intro hh
      apply hn
      exact funext fun i => unique_bin hx (Set.mem_univ_pi.mp hh i) (Set.mem_univ_pi.mp hb i)
    intro hn
    rw [active,mem_filter,not_and] at hn
    have he := not_nonempty_iff_eq_empty.mp (fun h => hn hr ⟨hp,h⟩)
    rw [Set.indicator_of_mem hb,dataValue,he]
    simp
  rw [data_outside _ hx hu,mul_zero]
  exact sum_eq_zero fun _ hp => Set.indicator_of_notMem (fun h => hu (in_cube hx hp h)) _

lemma meas : Measurable (measured P x α F) := by
  unfold measured
  exact Finset.measurable_fun_sum _ fun p _ => measurable_const.indicator meas_box

theorem measured_int (hx : 2 ≤ x) :
    (∫ u, measured P x α F u) / ((k+1).factorial:ℝ) = normSum P x α F := by
  have fi (p : Fin k → ℕ) (hp : p ∈ active P x) :
      Integrable ((box x p).indicator (fun _ => ave P x α F p * dataValue P x p)) volume :=
    (integrableOn_const (ne_top_of_le_ne_top cube_finite
      (measure_mono (in_cube hx hp)))).integrable_indicator meas_box
  unfold measured normSum
  rw [integral_finsetSum _ fi,split_short,div_right_comm]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro p hp
  have h := (mem_filter.mp hp).2.1
  have hn : 0 < (num p:ℝ) := by exact_mod_cast num_pos h
  have hj := jac_pos hx h
  have he : 0 < ((endings P x p).card:ℝ) := by
    exact_mod_cast card_pos.mpr (mem_filter.mp hp).2.2
  rw [integral_indicator meas_box,setIntegral_const,smul_eq_mul,box_vol hx h,dataValue,ave]
  field_simp

#print axioms measured_eq
#print axioms measured_int

end ZwsAudit.Slice
end
