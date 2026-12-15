import ZwsCheckSliceTotal

noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical Topology
namespace ZwsAudit.Slice
open PrimeSimplex
variable {k m x q n d j a b : ℕ} {δ α β ε c C t : ℝ} {p : Fin k → ℕ} {u : Fin k → ℝ} {P : (Fin (k+1) → ℝ) → Prop} {F : (Fin k → ℝ) → ℝ}

open ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Sieve
variable {v z : Fin (k+1) → ℕ} {w : ℕ → ℝ} {r l : ℕ} {D ρ η : ℝ}
variable {G : (i : ℕ) → (Fin i → ℝ) → ℝ}

def masked (n : ℕ) (δ y : ℝ) (m : ℕ) :=
  if m ∈ Grid.samplesIn n δ then Box.signal n y (n-m) / log n else 0

lemma mask_value (hw : Window n (n/2) (5*n/8)) (hd : 0 < δ) (y : ℝ) :
    value n δ (masked n δ y) = Flip.residual n δ (1/100) y := by
  have h1 := Box.join (n:=n) (t:=δ) (S:=∅) (empty_subset _) y
  simp only [Box.retained,sdiff_empty,Box.carried,sum_empty,add_zero] at h1
  have hl : 0 < log n := log_pos (by have := hw.large;exact_mod_cast (by omega : 1<n))
  rw [← h1,value,← sum_subset (Grid.sub_mid hw hd)
    (f:=fun m => masked n δ y m * theta (n-m)) (fun m _ hn => by simp [masked,hn]),
    ← Grid.sample_identity hw hd,mul_sum]
  apply sum_congr rfl
  intro p hp
  have hm : n-p ∈ Grid.samplesIn n δ := mem_image.mpr ⟨p,hp,rfl⟩
  rw [masked,ite_eq_left hm,Nat.sub_sub_self (Grid.in_mid hw hd hp).2.2]
  field_simp

def receipt (δ c : ℝ) (G : (i : ℕ) → (Fin i → ℝ) → ℝ) :=
  (∀ i ∈ grades δ, Continuous (G i)) ∧ (∀ i ∈ grades δ, ∀ u, 0 ≤ G i u) ∧
    4*packet δ G < c

theorem reject (g₀ : Global) (hd : 0 < δ) (hd' : δ ≤ 1) (h : receipt δ c G) (y : ℝ) :
    ∀ᶠ n : ℕ in atTop, Even n → c * bench n < Flip.residual n δ (1/100) y →
      ¬ envelope n δ (masked n δ y) G := by
  filter_upwards [central_cap g₀ hd hd' h.1 h.2.1 (sub_pos.mpr h.2.2),whole_window]
    with n hh hw ev hgap hcov
  have h1 := hh ev _ hcov
  rw [mask_value (hw ev).1 hd,add_sub_cancel] at h1
  exact hgap.not_ge h1

def passes (n : ℕ) (δ : ℝ) (G : (i : ℕ) → (Fin i → ℝ) → ℝ) : Prop :=
  (receipt δ (624/1000) G ∧ envelope n δ (masked n δ (2/100)) G) ∨
  (receipt δ (735/1000) G ∧ envelope n δ (masked n δ (201/20000)) G)

theorem forced (g₀ : Global) :
    ∃ d : ℝ, 0 < d ∧ d < 1/100 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d →
      ∀ G : (i : ℕ) → (Fin i → ℝ) → ℝ,
        ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ threshold n → ¬ passes n δ G := by
  obtain ⟨d,hd,hb,hr⟩ := Flip.forced g₀
  refine ⟨d,hd,hb,fun δ hδ he G => ?_⟩
  have hh : ∀ c y : ℝ, ∀ᶠ n : ℕ in atTop, Even n →
      c*bench n < Flip.residual n δ (1/100) y →
      ¬ (receipt δ c G ∧ envelope n δ (masked n δ y) G) := by
    intro c y
    by_cases ht : receipt δ c G
    · filter_upwards [reject g₀ hδ (by linarith) ht y] with n h ev hc h0
      exact h ev hc h0.2
    exact Eventually.of_forall fun _ _ _ h => ht h.1
  filter_upwards [hr δ hδ he,hh (624/1000) (2/100),hh (735/1000) (201/20000)]
    with n hf h1 h2 ev hm
  exact not_or.mpr ⟨h1 ev (hf ev hm).1,h2 ev (hf ev hm).2⟩

#print axioms mask_value
#print axioms reject
#print axioms forced

end ZwsAudit.Slice
end
