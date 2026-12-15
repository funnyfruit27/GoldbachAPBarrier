import ZwsCheckSliceCentral

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace ZwsAudit.Slice
open PrimeSimplex
variable {k m x q n d j a b : ℕ} {δ α β ε c C t : ℝ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}

open ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Sieve
variable {v z : Fin (k+1) → ℕ} {w : ℕ → ℝ} {r l : ℕ} {D ρ η : ℝ}

def dominated (x : ℕ) (δ : ℝ) (w : ℕ → ℝ) (F : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ v : Fin (k+1) → ℕ, primes v → num v ∈ layer x δ k →
    w (num v) ≤ F (coords (base v) (num v))

lemma ordinary (hx : 4 ≤ x) (hd : 0 < δ) (hf : ∀ u, 0 ≤ F u)
    (hw : dominated x δ w F) :
    (∑ m ∈ layer x δ k, w m) ≤ normSum (plain δ) x (3/4) F * Z x := by
  let P := plain (k:=k) δ
  let U := layer x δ k
  let T := (distinct P x).filter (fun v => num v ∈ U)
  have sub : T ⊆ cut P x (3/4) := by
    intro v hv
    obtain ⟨h1,h2⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(mem_filter.mp h1).1,(layer_info hx h2).2.1⟩
  have hh := accounting (plain_sym (k:=k) δ) x (fun m => if m ∈ U then w m else 0)
  have he : ((PrimeSimplex.select P x).filter (· ∈ U)) = U := by
    ext m
    rw [mem_filter]
    exact ⟨And.right,fun hm => ⟨selected hx hd hm,hm⟩⟩
  change (∑ v ∈ distinct P x, if num v ∈ U then w (num v) else 0) =
    ((k+1).factorial:ℝ) * ∑ m ∈ PrimeSimplex.select P x, if m ∈ U then w m else 0 at hh
  rw [← sum_filter,← sum_filter,he] at hh
  have hZ : 0 < Z x := div_pos (by positivity) (mul_pos (by norm_num)
    (log_pos (by exact_mod_cast (by omega : 1 < x))))
  rw [normSum,div_mul_cancel₀ _ hZ.ne',le_div_iff₀ (by positivity),mul_comm,← hh]
  calc
    _ ≤ ∑ v ∈ T, F (coords (base v) (num v)) := by
      refine sum_le_sum fun v hv => ?_
      have hh' := mem_filter.mp hv
      exact hw v (mem_ordered.mp (mem_filter.mp hh'.1).1).1 hh'.2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => hf _)

lemma usual_limit (hd : 0 < δ) (hc : Continuous F) :
    Tendsto (fun x => normSum (plain δ) x (3/4) F)
      atTop (𝓝 (weightedMass (plain δ) F / 2)) := by
  have h := slice_limit (α:=3/4) (by norm_num) (by norm_num) hd hc
    (fun _ : Fin 0 => fun _ => 0) (fun _ => 0)
  rw [show 2*(1-3/4:ℝ) = 1/2 by norm_num,one_div,inv_mul_eq_div] at h
  exact h

#print axioms ordinary
#print axioms usual_limit

end ZwsAudit.Slice
end
