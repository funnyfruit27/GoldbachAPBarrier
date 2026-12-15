import ZwsCheckSliceMap
import ZwsCheckSliceMean

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace ZwsAudit.Slice
open PrimeSimplex
variable {k m x q n d j a b : ℕ} {δ α β ε c C t : ℝ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}

variable {A : Fin m → Fin (k+1) → ℝ} {bnd : Fin m → ℝ}

def weightedMass (P : (Fin (k+1) → ℝ) → Prop) (F : (Fin k → ℝ) → ℝ) :=
  (∫ w in region P, F w * (∏ i, lift w i)⁻¹) / ((k+1).factorial:ℝ)

theorem point_limit (ha : 1/2 ≤ α) (hb : α ≤ 1) (hd : 0 < δ) (hc : Continuous F)
    (hf : u ∉ frontier (region (S δ A bnd))) :
    Tendsto (fun x => measured (S δ A bnd) x α F u)
      atTop (𝓝 (2*(1-α) * (region (S δ A bnd)).indicator
        (fun w => F w * (∏ i, lift w i)⁻¹) u)) := by
  by_cases hg : u ∈ region (S δ A bnd)
  · have h := (ave_limit ha hb hd (hc.continuousAt (x:=u)) hf hg).mul (pointwise hd hf)
    rw [target,Set.indicator_of_mem hg,mul_comm (F u),mul_assoc] at h
    rw [Set.indicator_of_mem hg]
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2] with x hx
    exact (measured_eq hx _).symm
  rw [Set.indicator_of_notMem hg,mul_zero]
  apply tendsto_const_nhds.congr'
  by_cases hu : u ∈ cube k
  · filter_upwards [eventually_ge_atTop 2,away hu hf] with x hx hh
    have he : endings (S δ A bnd) x (vector x u) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun q hq => ?_
      obtain ⟨h,h'⟩ := (mem_endings (vector_spec hx hu).1).mp hq
      exact hg ((hh _ h).mp h')
    rw [measured_eq hx, data_value _ hx hu,dataValue,he]
    simp
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [measured_eq hx,data_outside _ hx hu,mul_zero]

lemma bounded_means (hd : 0 < δ) (hc : Continuous F)
    (A : Fin m → Fin (k+1) → ℝ) (bnd : Fin m → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℕ) (α : ℝ) (p : Fin k → ℕ), primes p →
      |ave (S δ A bnd) x α F p| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:Fin k → ℝ)) (b:=1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 0 C,le_max_left _ _,fun x α p hp => ?_⟩
  apply mean_bound (filter_subset _ _) (le_max_left _ _)
  intro q hq
  have hq' := (mem_endings hp).mp (mem_filter.mp hq).1
  have hpr := ((inWhole _ (num_pos hp)).mp hq'.1).1
  have hm : coords p (num p*q) ∈ region (S δ A bnd) := by
    change S δ A bnd (lift (coords p (num p*q)))
    rw [lift_coords hp hpr]
    exact hq'.2
  have h0 := Set.mem_univ_pi.mp (region_cube hd hm)
  rw [← Real.norm_eq_abs]
  exact (hC _ ⟨fun i => (h0 i).1.le,fun i => (h0 i).2⟩).trans (le_max_right _ _)

theorem slice_limit (ha : 1/2 ≤ α) (hb : α ≤ 1) (hd : 0 < δ) (hc : Continuous F)
    (A : Fin m → Fin (k+1) → ℝ) (bnd : Fin m → ℝ) :
    Tendsto (fun x => normSum (S δ A bnd) x α F) atTop
      (𝓝 (2*(1-α) * weightedMass (S δ A bnd) F)) := by
  let P := S δ A bnd
  obtain ⟨C,hC,hB⟩ := bounded_means hd hc A bnd
  let B := (cube k).indicator (fun _ => C * majorant k δ)
  have hB' : Integrable B volume := (integrableOn_const cube_finite).integrable_indicator meas_cube
  have hb' : ∀ᶠ x : ℕ in atTop, ∀ᵐ u ∂volume, ‖measured P x α F u‖ ≤ B u := by
    filter_upwards [eventually_ge_atTop 2,uniform_value (A:=A) (c:=bnd) hd] with x hx hh
    apply Eventually.of_forall
    intro u
    rw [measured_eq hx]
    by_cases hu : u ∈ cube k
    · have hp := (vector_spec hx hu).1
      rw [data_value _ hx hu,norm_mul,Real.norm_eq_abs]
      exact (mul_le_mul (hB x α _ hp) (hh _ hp) (norm_nonneg _) hC).trans_eq
        (Set.indicator_of_mem hu (fun _ => C * majorant k δ)).symm
    rw [data_outside _ hx hu,mul_zero,norm_zero]
    exact (Set.indicator_of_notMem hu (fun _ => C * majorant k δ)).symm.le
  have hf : ∀ᵐ u ∂volume, u ∉ frontier (region P) := by
    rw [ae_iff]
    simpa using convex_region.addHaar_frontier (s:=region P) volume
  have ht := tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall (fun x => (meas (P:=P) (x:=x) (α:=α) (F:=F)).aestronglyMeasurable))
    hb' hB' (hf.mono fun _ hu => point_limit ha hb hd hc hu)
  have hv := ht.div_const ((k+1).factorial:ℝ)
  rw [integral_const_mul,integral_indicator region_closed.measurableSet,mul_div_assoc] at hv
  apply hv.congr'
  filter_upwards [eventually_ge_atTop 2] with x hx
  exact measured_int hx

#print axioms point_limit
#print axioms slice_limit

end ZwsAudit.Slice
end
