import ZwsCheckCubePivot

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def Regular (φ : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ l : List ℝ, l.length ≤ 3 → (∀ x ∈ l, 0 ≤ x) → ∀ u, |Wave.diff φ l u| ≤ C * l.prod

lemma outer_bound {φ : ℝ → ℝ} {l : List ℝ} (h : ∀ t, |Wave.diff φ l t| ≤ C)
    (w : List ℝ) (x : ℝ) :
    |Wave.diff φ (w ++ l) x| ≤ (2:ℝ)^w.length * C := by
  induction w generalizing x with
  | nil => simpa using h x
  | cons a w ih =>
    rw [List.cons_append,Wave.diff,List.length_cons,pow_succ]
    linarith only [abs_sub (Wave.diff φ (w ++ l) x) (Wave.diff φ (w ++ l) (x-a)),
      ih x,ih (x-a)]

lemma permute (hs : U ⊆ m.primeFactors) (n : ℕ) :
    (Wave.lengths n m).Perm
      (((m.primeFactors \ U).toList.map (coordinate n)) ++ U.toList.map (coordinate n)) := by
  rw [← List.map_append]
  refine List.Perm.map (coordinate n) ?_
  have hd : (m.primeFactors \ U).toList.Disjoint U.toList := by
    intro q hq hv
    exact (mem_sdiff.mp (mem_toList.mp hq)).2 (mem_toList.mp hv)
  refine List.perm_of_nodup_nodup_toFinset_eq (List.nodup_dedup _)
    (List.nodup_append.mpr ⟨nodup_toList _,nodup_toList _,fun _ h _ h' he => hd h (he.symm ▸ h')⟩) ?_
  rw [List.toFinset_dedup,Nat.toFinset_factors,List.toFinset_append,toList_toFinset,toList_toFinset,
    sdiff_union_of_subset hs]

lemma selected_bound {φ : ℝ → ℝ} (hf : Regular φ C)
    (hs : U ⊆ m.primeFactors) (hu : U.card ≤ 3) (n : ℕ) (x : ℝ) :
    |Wave.diff φ (Wave.lengths n m) x| ≤
      (2:ℝ)^(m.primeFactors \ U).card * (C * ∏ q ∈ U, coordinate n q) := by
  have h1 : ∀ z ∈ U.toList.map (coordinate n), 0 ≤ z := by
    intro z hz
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hz
    exact x_nn n q
  have h2 := hf _ (by simpa only [List.length_map,length_toList] using hu :
    (U.toList.map (coordinate n)).length ≤ 3) h1
  have h3 := outer_bound h2 ((m.primeFactors \ U).toList.map (coordinate n)) x
  rw [Wave.diff_perm _ (permute hs n)]
  simpa only [List.length_map,length_toList,Finset.prod_map_toList] using h3

#print axioms outer_bound
#print axioms permute
#print axioms selected_bound

end ZwsAudit.Cube
end
