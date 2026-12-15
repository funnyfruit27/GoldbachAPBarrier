import ZwsCheckSliceAll

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace ZwsAudit.Slice
open PrimeSimplex
variable {k m x q n d j a b : ℕ} {δ α β ε c C t : ℝ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}

open ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Sieve
variable {v z : Fin (k+1) → ℕ} {w : ℕ → ℝ} {r l : ℕ} {D ρ η : ℝ}
variable {G : (i : ℕ) → (Fin i → ℝ) → ℝ}

def packet (δ : ℝ) (G : (i : ℕ) → (Fin i → ℝ) → ℝ) :=
  ∑ i ∈ grades δ, weightedMass (plain δ) (G i)

def envelope (n : ℕ) (δ : ℝ) (w : ℕ → ℝ) (G : (i : ℕ) → (Fin i → ℝ) → ℝ) :=
  ∀ i ∈ grades δ, dominated (n/2) δ w (G i)

def value (n : ℕ) (δ : ℝ) (w : ℕ → ℝ) :=
  log n * ∑ m ∈ Grid.mid n δ, w m * theta (n-m)

lemma cap_all (g₀ : Global) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : ∀ i ∈ grades δ, Continuous (G i)) (hf : ∀ i ∈ grades δ, ∀ u, 0 ≤ G i u)
    (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ w, envelope (2*x) δ w G →
      value (2*x) δ w ≤ (4*packet δ G + ε)*bench (2*x) := by
  let η := ε / ((grades δ).card+1:ℝ)
  have hη : 0 < η := by unfold η;positivity
  have hs : ∀ᶠ x : ℕ in atTop, ∀ i ∈ grades δ, ∀ w, dominated x δ w (G i) →
      reflected x i δ w ≤ (4*weightedMass (plain δ) (G i)+η)*bench (2*x) :=
    (eventually_all_finset _).mpr fun i hi => cap g₀ hd hd' (hc i hi) (hf i hi) hη
  filter_upwards [hs,eventually_ge_atTop 36] with x hh hx w hw
  unfold envelope at hw
  rw [show 2*x/2=x by omega] at hw
  rw [value,exact_center (by omega),decompose_all (by omega) hd]
  apply (sum_le_sum (fun i hi => hh i hi w (hw i hi))).trans
  rw [← sum_mul,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (Hinge.bench_pos (by omega) (even_two_mul _)).le
  apply add_le_add_right
  unfold η
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

theorem central_cap (g₀ : Global) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : ∀ i ∈ grades δ, Continuous (G i)) (hf : ∀ i ∈ grades δ, ∀ u, 0 ≤ G i u)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ w, envelope n δ w G →
      value n δ w ≤ (4*packet δ G + ε)*bench n := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (cap_all g₀ hd hd' hc hf he)
  filter_upwards [eventually_ge_atTop (2*X)] with n hn ev
  obtain ⟨x,hx⟩ := ev
  rw [show n=2*x by omega]
  exact hX x (by omega)

#print axioms cap_all
#print axioms central_cap

end ZwsAudit.Slice
end
