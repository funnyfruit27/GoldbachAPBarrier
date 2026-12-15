import ZwsCheckSliceNormalize
import ZwsCheckSliceEnvelope

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace ZwsAudit.Slice
open PrimeSimplex
variable {k m x q n d j a b : ℕ} {δ α β ε c C t : ℝ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}

open ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Sieve
variable {v z : Fin (k+1) → ℕ} {w : ℕ → ℝ} {r l : ℕ} {D ρ η : ℝ}

lemma tiny (A B : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ (A+η*B+η)*(4+η)+η ≤ 4*A+ε := by
  have hc : Continuous (fun t : ℝ => (A+t*B+t)*(4+t)+t) := by fun_prop
  have h : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), (A+t*B+t)*(4+t)+t < 4*A+ε :=
    (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).eventually
      (gt_mem_nhds (by simp only [zero_mul,add_zero];linarith))
  obtain ⟨η,hη,h'⟩ := ((eventually_mem_nhdsWithin).and h).exists
  exact ⟨η,hη,h'.le⟩

lemma assemble (h0 : 0 ≤ c) (hs : 0 ≤ α) (hb : 0 ≤ β)
    {A J R Z M : ℝ} (h1 : R ≤ c*(α*J)+Z) (h2 : c ≤ A*β)
    (h3 : Z ≤ η*(β*α)) (h4 : J ≤ 4+η) (h5 : A*(4+η)+η ≤ M)
    (hη : 0 < η) : R ≤ M*(β*α) := by
  calc
    _ ≤ c*(α*J)+Z := h1
    _ ≤ c*(α*(4+η)) + η*(β*α) := by gcongr
    _ ≤ A*β*(α*(4+η)) + η*(β*α) := by gcongr
    _ = (A*(4+η)+η)*(β*α) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 (mul_nonneg hb hs)

def reflected (x k : ℕ) (δ : ℝ) (w : ℕ → ℝ) :=
  log (2*x:ℕ) * ∑ m ∈ layer x δ k, w m * theta (2*x-m)

theorem cap (g₀ : Global) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : Continuous F) (hf : ∀ u, 0 ≤ F u) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ w, dominated x δ w F →
      reflected x k δ w ≤ (4*weightedMass (plain δ) F + ε)*bench (2*x) := by
  obtain ⟨η,hη,hsmall⟩ := tiny (weightedMass (plain δ) F)
    (weightedMass (plain (k:=k) δ) (fun _ => 1)) he
  obtain ⟨j,hj,hcost⟩ := Grid.choose_index hη
  let t := Grid.step j δ
  have ht : 0 < t := (Grid.step_info hj hd hd').1
  let G := fun u => F u + η
  have hG : Continuous G := hc.add continuous_const
  have h0 : ∀ u, 0 ≤ G u := fun u => add_nonneg (hf u) hη.le
  filter_upwards [eventually_ge_atTop 4,canopy_bound (δ:=δ) hc hf ht hη,
    canopy_gentle (δ:=δ) hG ht,plain_cost hd hG h0 hη,
    tends_double.eventually (Grid.soft_cap g₀ hj hd hd'),
    tends_double.eventually (Grid.remainder ht hη)] with x hx hA hB hC hD hE w hw
  let f := canopy x k δ t w
  have ev : Even (2*x) := even_two_mul _
  have hf' : dominated x δ f G := hA _ hw
  have hpr := hD ev (3*x/4+1) (x-1) (by omega) _ (hB _ hf')
  have hsum := hC f hf'
  unfold f at hsum
  rw [← canopy_charge] at hsum
  have hT : 0 ≤ ∑ m ∈ full x δ, liftWeight x f m :=
    sum_nonneg fun m _ => mul_nonneg (log_natCast_nonneg _) upper_nn
  have hs := (zero_le_one.trans (sigma_ge (by omega : 2 ≤ 2*x) ev))
  have hsp : 0 ≤ span x := by rw [span_eq];positivity
  apply (canopy_gain x k δ t w).trans
  refine assemble hT hs hsp hpr hsum (hE ev) hcost ?_ hη
  unfold G
  rw [mass_shift hd hc]
  exact hsmall

#print axioms cap

end ZwsAudit.Slice
end
