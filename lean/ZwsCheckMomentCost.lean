import ZwsCheckMomentSplit
import ZwsCheckMomentCharge

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ZwsAudit.Moment
open AquilaSpline
variable {k m n i j : ℕ} {δ α β ε c C t R a : ℝ} {p h f q g : ℝ → ℝ}

open Finset Real PrimeSimplex ZwsAudit.Balance ZwsAudit.Sieve ZwsAudit.Hinge
variable {v : Fin k → ℕ} {d x : ℕ} {J : Finset (Fin k)}
open ZwsAudit.Slice
variable {K : ℝ × ℝ → ℝ} {u : Fin k → ℝ} {y : Fin (k+1) → ℕ} {η : ℝ}

def cost (f p : ℝ → ℝ) :=
  2 * ((∑' k, AquilaSpline.variation 1 f k) + p 0)

def lifted (f : ℝ → ℝ) (η : ℝ) (k : ℕ) (u : Fin k → ℝ) := hurt f k u + η

def bulk (δ : ℝ) := packet δ (fun _ _ => 1)

lemma packet_eq (hf : Continuous f) (hd : 0 < δ) (η : ℝ) :
    packet δ (lifted f η) = packet δ (hurt f) + η * bulk δ := by
  unfold bulk packet lifted
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun k _ => mass_shift hd (hurt_cont hf k) η

theorem one_side (hp : primitivePair f p h) (hd : 0 < δ) :
    4*packet δ (hurt f) ≤ cost f p := by
  have h1 : packet δ (hurt f) ≤ ∑ k ∈ grades δ, loss 1 f k :=
    sum_le_sum (fun k _ => pay hp hd k)
  unfold cost
  linarith only [h1,partial_loss hp zero_lt_one (grades δ)]

theorem slack (hp : primitivePair f p h) (hd : 0 < δ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ 4*packet δ (lifted f η) + η ≤ cost f p + ε := by
  let C := 4 * |bulk δ| + 1
  have hc : 0 < C := by unfold C;positivity
  have h1 : 0 < ε / C := by positivity
  refine ⟨ε/C,h1,?_⟩
  rw [packet_eq hp.continuous hd]
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self (bulk δ)) h1.le
  have h3 := div_mul_cancel₀ ε hc.ne'
  change ε/C * (4*|bulk δ|+1) = ε at h3
  linarith only [one_side hp hd,h2,h3]

#print axioms packet_eq
#print axioms one_side
#print axioms slack

end ZwsAudit.Moment
end
