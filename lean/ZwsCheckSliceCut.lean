import Conjectures.Goldbach.FixedEvenReflectedPrimesOnFixedFactorSimplex.FactorSimplexCount

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace ZwsAudit.Slice
open PrimeSimplex
variable {k m x q n d j a b : ℕ} {δ α β ε c C t : ℝ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}

lemma split_ordered (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ)
    (f : (Fin (k+1) → ℕ) → ℝ) :
    (∑ p ∈ ordered P x, f p) =
      ∑ p ∈ active P x, ∑ q ∈ endings P x p, f (put p q) := by
  symm
  rw [sum_sigma']
  apply sum_bij (fun v _ => put v.1 v.2)
  · intro v hv
    exact classified.mpr (mem_sigma.mp hv)
  · rintro ⟨p,q⟩ _ ⟨p',q'⟩ _ h
    change put p q = put p' q' at h
    have h1 : p = p' := funext fun i => by simpa using congrFun h i.castSucc
    have h2 : q = q' := by simpa using congrFun h (Fin.last k)
    rw [h1,h2]
  · intro v hv
    let p := fun i : Fin k => v i.castSucc
    have he : put p (v (Fin.last k)) = v := by
      funext i
      induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [p]
    exact ⟨⟨p,v (Fin.last k)⟩,mem_sigma.mpr (classified.mp (he.symm ▸ hv)),he⟩
  intro v _
  rfl

def cut (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) (α : ℝ) :=
  (ordered P x).filter (fun p => α*x < (num p:ℝ))

def shorter (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) (α : ℝ) (p : Fin k → ℕ) :=
  (endings P x p).filter (fun q : ℕ => α * endScale x p < (q:ℝ))

def base (v : Fin (k+1) → ℕ) (i : Fin k) := v i.castSucc

lemma split_short (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) (α : ℝ)
    (F : (Fin k → ℝ) → ℝ) :
    (∑ v ∈ cut P x α, F (coords (base v) (num v))) =
      ∑ p ∈ active P x, ∑ q ∈ shorter P x α p, F (coords p (num p*q)) := by
  rw [cut,Finset.sum_filter,split_ordered]
  apply sum_congr rfl
  intro p hp
  have hn : 0 < (num p:ℝ) := by exact_mod_cast num_pos (mem_filter.mp hp).2.1
  rw [shorter,Finset.sum_filter]
  apply sum_congr rfl
  intro q _
  have hb : base (put p q) = p := funext fun i => by simp [base]
  simp only [hb,put_num,endScale,← mul_div_assoc,div_lt_iff₀ hn,mul_comm (q:ℝ) (num p),Nat.cast_mul]

def ave (P : (Fin (k+1) → ℝ) → Prop) (x : ℕ) (α : ℝ) (F : (Fin k → ℝ) → ℝ)
    (p : Fin k → ℕ) :=
  (∑ q ∈ shorter P x α p, F (coords p (num p*q))) / (endings P x p).card

lemma mean_bound {T W : Finset ℕ} {w : ℕ → ℝ} (hT : T ⊆ W) (hc : 0 ≤ C)
    (hw : ∀ q ∈ T, |w q| ≤ C) : |(∑ q ∈ T, w q) / (W.card:ℝ)| ≤ C := by
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg W.card : 0 ≤ (W.card:ℝ))]
  by_cases h : W = ∅
  · simp [h,hc]
  have hW : 0 < (W.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  apply (div_le_iff₀ hW).mpr
  calc
    _ ≤ ∑ q ∈ T, |w q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ T, C := sum_le_sum hw
    _ = C * T.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hT)) hc

lemma ave_bound (hc : 0 ≤ C) (hw : ∀ v, |F v| ≤ C) :
    |ave P x α F p| ≤ C :=
  mean_bound (filter_subset _ _) hc (fun _ _ => hw _)

#print axioms split_short
#print axioms ave_bound

end ZwsAudit.Slice
end
