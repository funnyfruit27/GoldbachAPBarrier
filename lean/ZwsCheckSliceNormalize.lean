import ZwsCheckSliceCount

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace ZwsAudit.Slice
open PrimeSimplex
variable {k m x q n d j a b : ℕ} {δ α β ε c C t : ℝ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}

open ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Sieve
variable {v z : Fin (k+1) → ℕ} {w : ℕ → ℝ} {r l : ℕ} {D ρ η : ℝ}

def span (x : ℕ) := expected (2*x/2) (5*(2*x)/8)

theorem span_eq (x : ℕ) : span x = (↑(x/4:ℕ):ℝ) := by
  unfold span expected
  rw [show 5*(2*x)/8=2*x/2+x/4 by omega,Nat.cast_add]
  ring

lemma span_ratio : Tendsto (fun x : ℕ => span x / x) atTop (𝓝 (1/4)) := by
  have h : Tendsto (fun x : ℕ => (1:ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 := (tendsto_const_nhds (x:=(1:ℝ)/4)).sub h
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with x hx
    have hp : 0 < (x:ℝ) := by positivity
    have hi : (x:ℝ) ≤ 4*↑(x/4:ℕ)+4 := by exact_mod_cast (by omega : x ≤ 4*(x/4)+4)
    rw [span_eq]
    field_simp
    linarith only [hi]
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hp : 0 < (x:ℝ) := by positivity
  have hi : 4*(↑(x/4:ℕ):ℝ) ≤ x := by exact_mod_cast (by omega : 4*(x/4) ≤ x)
  rw [span_eq]
  field_simp
  linarith only [hi]

lemma span_scale : Tendsto (fun x : ℕ => log (2*x:ℕ)*Z x / span x) atTop (𝓝 2) := by
  have hh := (((logProd (α:=2) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).div_const 2).div span_ratio (by norm_num)
  norm_num at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 4] with x hx
  have hs : 0 < span x := by
    rw [span_eq]
    exact_mod_cast (by omega : 0 < x/4)
  have hl : 0 < log x := log_pos (by exact_mod_cast (by omega : 1 < x))
  simp only [Pi.div_apply,Nat.cast_mul,Nat.cast_ofNat,Z]
  field_simp

theorem plain_cost (hd : 0 < δ) (hc : Continuous F) (hf : ∀ u, 0 ≤ F u) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ w, dominated x δ w F →
      log (2*x:ℕ) * (∑ m ∈ layer x δ k, w m) ≤ (weightedMass (plain δ) F + ε) * span x := by
  have h := (usual_limit hd hc).mul span_scale
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  filter_upwards [eventually_ge_atTop 4,h.eventually (gt_mem_nhds
    (lt_add_of_pos_right (weightedMass (plain δ) F) he))] with x hx hh w hw
  have hs : 0 < span x := by
    rw [span_eq]
    exact_mod_cast (by omega : 0 < x/4)
  apply (mul_le_mul_of_nonneg_left (ordinary hx hd hf hw) (log_natCast_nonneg _)).trans
  rw [← div_le_iff₀ hs]
  convert hh.le using 1
  ring

lemma mass_shift (hd : 0 < δ) (hc : Continuous F) (c : ℝ) :
    weightedMass (plain δ) (fun u => F u + c) = weightedMass (plain δ) F +
      c * weightedMass (plain (k:=k) δ) (fun _ => 1) := by
  have h := (usual_limit hd hc).add
    ((usual_limit (F:=fun _ : Fin k → ℝ => (1:ℝ)) hd continuous_const).const_mul c)
  have h' := usual_limit (F:=fun u => F u + c) hd (hc.add (continuous_const (y:=c)))
  have he : Tendsto (fun x => normSum (plain δ) x (3/4) (fun u => F u + c))
      atTop (𝓝 (weightedMass (plain δ) F / 2 +
        c*(weightedMass (plain (k:=k) δ) (fun _ => 1)/2))) := by
    apply h.congr
    intro x
    simp only [normSum,sum_add_distrib,sum_const,nsmul_eq_mul]
    ring
  linarith only [tendsto_nhds_unique h' he]

#print axioms span_scale
#print axioms plain_cost
#print axioms mass_shift

end ZwsAudit.Slice
end
