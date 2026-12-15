import ZwsCheckSliceThin
import ZwsCheckSliceCut

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace ZwsAudit.Slice
open PrimeSimplex
variable {k m x q n d j a b : ℕ} {δ α β ε c C t : ℝ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}

variable {A : Fin m → Fin (k+1) → ℝ} {bnd : Fin m → ℝ}

def frac (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) (α : ℝ) (p : Fin k → ℕ) :=
  ((shorter P x α p).card:ℝ) / (endings P x p).card

lemma diff_ave (hu : u ∈ cube k) (hc : ContinuousAt F u) (P : (Fin (k+1) → ℝ) → Prop)
    (α : ℝ) :
    Tendsto (fun x => ave P x α F (vector x u) - F u * frac P x α (vector x u))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let V := {v | dist (F v) (F u) < ε / 2}
  have hV : V ∈ 𝓝 u := hc.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos he))
  filter_upwards [eventually_ge_atTop 2,coords_uniform hu hV] with x hx hh
  rw [Real.dist_eq,sub_zero]
  have h : ∀ q ∈ shorter P x α (vector x u),
      |F (coords (vector x u) (num (vector x u) * q)) - F u| ≤ ε / 2 := by
    intro q hq
    have h1 := ((mem_endings (vector_spec hx hu).1).mp (mem_filter.mp hq).1).1
    have h2 := ((inWhole _ (num_pos (vector_spec hx hu).1)).mp h1).2
    have h3 := hh _ h2
    simp only [V, Set.mem_ofPred_eq,Real.dist_eq] at h3
    exact h3.le
  have hh' := mean_bound (w := fun q => F (coords (vector x u) (num (vector x u)*q)) - F u)
    (T := shorter P x α (vector x u)) (W := endings P x (vector x u))
    (filter_subset _ _) (half_pos he).le h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ (F u),sub_div,mul_div_assoc] at hh'
  exact hh'.trans_lt (half_lt_self he)

theorem ave_limit (ha : 1/2 ≤ α) (hb : α ≤ 1) (hd : 0 < δ) (hc : ContinuousAt F u)
    (hf : u ∉ frontier (region (S δ A bnd))) (hg : u ∈ region (S δ A bnd)) :
    Tendsto (fun x => ave (S δ A bnd) x α F (vector x u))
      atTop (𝓝 (F u * (2*(1-α)))) := by
  have hu := region_cube hd hg
  have ht := (fractionLimit ha hb).comp (scale_infinite hu (hd.trans_le (hg.1 _)))
  have h1 : Tendsto (fun x => frac (S δ A bnd) x α (vector x u)) atTop (𝓝 (2*(1-α))) := by
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 2,away hu hf] with x hx he
    have hw : endings (S δ A bnd) x (vector x u) = whole (endScale x (vector x u)) := by
      ext q
      rw [mem_endings (vector_spec hx hu).1]
      exact ⟨And.left,fun h => ⟨h,(he _ h).mpr hg⟩⟩
    rw [frac,shorter,hw]
    rfl
  have hh := (diff_ave hu hc (S δ A bnd) α).add (h1.const_mul (F u))
  rw [zero_add] at hh
  apply hh.congr
  intro x
  exact sub_add_cancel _ _

#print axioms ave_limit

end ZwsAudit.Slice
end
