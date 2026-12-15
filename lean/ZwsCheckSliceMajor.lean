import ZwsCheckSliceCount

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace ZwsAudit.Slice
open PrimeSimplex
variable {k m x q n d j a b : ℕ} {δ α β ε c C t : ℝ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}

open ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Sieve
variable {v z : Fin (k+1) → ℕ} {w : ℕ → ℝ} {r l : ℕ} {D ρ η : ℝ}

/- We maximize over tuples only within a single unordered histogram. No
   regularity in the integer variable itself is needed. -/
variable {U : Finset ℕ}

def values (D : ℝ) (U : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) :=
  insert (0:ℝ) ((U.filter (fun r => (Grid.hist D r).Perm (Grid.hist D m))).image w)

def upper (D : ℝ) (U : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) :=
  (values D U w m).max' (insert_nonempty _ _)

lemma upper_le (h : 0 ≤ c)
    (hs : ∀ r ∈ U, (Grid.hist D r).Perm (Grid.hist D m) → w r ≤ c) :
    upper D U w m ≤ c := by
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl|hh
  · exact h
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hh
  exact hs _ (mem_filter.mp hr).1 (mem_filter.mp hr).2

lemma upper_dom (hm : m ∈ U) : w m ≤ upper D U w m :=
  le_max' _ _ (mem_insert_of_mem (mem_image.mpr
    ⟨m,mem_filter.mpr ⟨hm,List.Perm.refl _⟩,rfl⟩))

lemma upper_nn : 0 ≤ upper D U w m := le_max' _ _ (mem_insert_self _ _)

lemma upper_eq (he : (Grid.hist D m).Perm (Grid.hist D r)) :
    upper D U w m = upper D U w r := by
  have h : values D U w m = values D U w r := by
    unfold values
    have h1 : U.filter (fun a => (Grid.hist D a).Perm (Grid.hist D m)) =
        U.filter (fun a => (Grid.hist D a).Perm (Grid.hist D r)) :=
      filter_congr fun _ _ => ⟨fun h => h.trans he,fun h => h.trans he.symm⟩
    rw [h1]
  unfold upper
  congr 1

lemma upper_zero (hm : m ∉ layer x δ k) (h : m ∈ full x δ) :
    upper D (layer x δ k) w m = 0 := by
  apply le_antisymm _ upper_nn
  refine upper_le le_rfl fun r hr hp => ?_
  have hk : Grid.rank r = Grid.rank m := by
    simpa only [Grid.rank,Grid.hist,List.length_map] using hp.length_eq
  exact (hm (mem_filter.mpr ⟨h,hk.symm.trans (mem_filter.mp hr).2⟩)).elim

theorem mate (hd : 0 < D) (hp : primes v) (hr : 0 < r)
    (he : (Grid.hist D (num v)).Perm (Grid.hist D r)) :
    ∃ z : Fin (k+1) → ℕ, primes z ∧ num z = r ∧ Grid.key D v = Grid.key D z := by
  have hk : Grid.rank (num v) = k+1 := Grid.rank_val hp
  have h := Grid.aligned hd (num_pos hp) hr he
  rw [hk] at h
  obtain ⟨f,g,hp₁,hp₂,h1,h2,h3⟩ := h
  obtain ⟨e,rfl⟩ := perm_of_num (p:=f) hp₁ hp h1.symm
  refine ⟨g ∘ e,fun i => hp₂ _,(Equiv.prod_comp e g).trans h2,?_⟩
  exact funext fun i => congrFun h3 (e i)

#print axioms upper_eq
#print axioms upper_zero
#print axioms mate

end ZwsAudit.Slice
end
