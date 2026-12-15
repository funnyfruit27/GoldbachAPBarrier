import ZwsCheckSliceClose
import ZwsCheckSliceMajor

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace ZwsAudit.Slice
open PrimeSimplex
variable {k m x q n d j a b : ℕ} {δ α β ε c C t : ℝ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}

open ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Sieve
variable {v z : Fin (k+1) → ℕ} {w : ℕ → ℝ} {r l : ℕ} {D ρ η : ℝ}

def canopy (x k : ℕ) (δ t : ℝ) (w : ℕ → ℝ) :=
  upper ((↑(2*x:ℕ):ℝ)^t) (layer x δ k) w

def liftWeight (x : ℕ) (w : ℕ → ℝ) (m : ℕ) := log (2*x:ℕ) * w m

lemma canopy_bound (hc : Continuous F) (hf : ∀ u, 0 ≤ F u) (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ w, dominated x δ w F →
      dominated x δ (canopy x k δ t w) (fun u => F u + ε) := by
  filter_upwards [close_coords hc he,eventually_ge_atTop 4] with x hh hx w hw v hp hm
  have hD : 1 ≤ (↑(2*x:ℕ):ℝ)^t :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ 2*x by omega)) ht.le
  refine upper_le (add_nonneg (hf _) he.le) fun r hr h => ?_
  obtain ⟨z,hq,heq,hkey⟩ := mate (zero_lt_one.trans_le hD) hp
    (full_info (mem_filter.mp hr).1).1 h.symm
  subst r
  exact (hw z hq hr).trans
    (hh _ hD z v hq hp (layer_info hx hr).1 (layer_info hx hm).1 hkey.symm)

theorem tends_double : Tendsto (fun x : ℕ => 2*x) atTop atTop :=
  tendsto_atTop_mono (fun x => show x ≤ 2*x by omega) tendsto_id

theorem canopy_gentle (hc : Continuous F) (ht : 0 < t) :
    ∀ᶠ x : ℕ in atTop, ∀ w, dominated x δ (canopy x k δ t w) F →
      Grid.Gentle (2*x) t (full x δ) (liftWeight x (canopy x k δ t w)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:Fin k → ℝ)) (b:=1)).exists_bound_of_continuousOn
    hc.continuousOn
  filter_upwards [eventually_ge_atTop 4,tends_double.eventually
    (Hinge.slow C 1 (show 0 < t/8 by positivity))] with x hx hh w hw
  have hl : 0 < Grid.light (2*x) t := by unfold Grid.light;positivity
  have h0 := log_natCast_nonneg (2*x)
  refine ⟨by positivity,fun m hm => ⟨div_nonneg (mul_nonneg h0 upper_nn) hl.le,
    div_le_one_of_le₀ ?_ hl.le⟩,?_⟩
  · by_cases hy : m ∈ layer x δ k
    · obtain ⟨v,_,hp,hv⟩ := Grid.canonical (full_info hm).1 (mem_filter.mp hy).2
      change num v = m at hv
      subst m
      have h2 := hC _ (raw_cube hx hp (layer_info hx hy).1)
      rw [Real.norm_eq_abs] at h2
      have hs := (hw v hp hy).trans ((le_abs_self _).trans h2)
      rw [liftWeight,mul_comm]
      apply (mul_le_mul_of_nonneg_right hs h0).trans
      simpa only [Grid.light,pow_one] using hh
    rw [liftWeight,canopy,upper_zero hy hm,mul_zero]
    exact hl.le
  intro m _ r _ hmr
  unfold liftWeight canopy
  rw [upper_eq hmr]
  exact le_add_of_nonneg_right (by positivity)

theorem canopy_charge (x k : ℕ) (δ t : ℝ) (w : ℕ → ℝ) :
    (∑ m ∈ full x δ, liftWeight x (canopy x k δ t w) m) =
      log (2*x:ℕ) * ∑ m ∈ layer x δ k, canopy x k δ t w m := by
  rw [mul_sum]
  symm
  apply sum_subset (filter_subset _ _)
  intro m hm hy
  rw [canopy,upper_zero hy hm,mul_zero]

theorem canopy_gain (x k : ℕ) (δ t : ℝ) (w : ℕ → ℝ) :
    log (2*x:ℕ) * (∑ m ∈ layer x δ k, w m * theta (2*x-m)) ≤
      ∑ m ∈ full x δ, liftWeight x (canopy x k δ t w) m * theta (2*x-m) := by
  have ht : ∀ m, 0 ≤ theta (2*x-m) := fun m => by
    unfold theta
    split
    · exact log_natCast_nonneg _
    · exact le_rfl
  have h0 := log_natCast_nonneg (2*x)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=layer x δ k)
    (f:=fun m => liftWeight x (canopy x k δ t w) m * theta (2*x-m)) (filter_subset _ _)
    (fun m _ _ => mul_nonneg (mul_nonneg h0 upper_nn) (ht m)))
  apply sum_le_sum
  intro m hm
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (upper_dom hm) h0) (ht m)

#print axioms canopy_bound
#print axioms canopy_gentle
#print axioms canopy_charge
#print axioms canopy_gain

end ZwsAudit.Slice
end
