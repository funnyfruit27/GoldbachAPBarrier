import ZwsCheckScreenedPrime

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Screened
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Hinge
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def bandSet (n : ℕ) (u v : ℝ) :=
  ((ambient n) ×ˢ (ambient n)).filter (fun p =>
    u < coordinate n p.1 + coordinate n p.2 ∧ coordinate n p.1 + coordinate n p.2 ≤ v)

def oneSide (n : ℕ) (u v : ℝ) (r : ℕ) :=
  (ambient n).filter (fun s =>
    u < coordinate n r + coordinate n s ∧ coordinate n r + coordinate n s ≤ v)

lemma in_band {u v : ℝ} {p : ℕ × ℕ} :
    p ∈ bandSet n u v ↔ p.1 ∈ ambient n ∧ p.2 ∈ ambient n ∧
    u < coordinate n p.1 + coordinate n p.2 ∧ coordinate n p.1 + coordinate n p.2 ≤ v := by
  simp only [bandSet,mem_filter,mem_product,and_assoc]

lemma band_side {u v : ℝ} (hl : 0 < log n) (hv : v ≤ right)
    (hr : r ∈ ambient n) (hs : s ∈ oneSide n u v r) : r ∈ stripPrime n := by
  rw [strip_spec hl hr]
  obtain ⟨hs,_,h⟩ := mem_filter.mp hs
  unfold right at hv
  linarith only [h,hv,(ambient_spec hl hs).2.1]

lemma inside_sub {u v : ℝ} (hl : 0 < log n) (r : ℕ) :
    oneSide n u v r ⊆ Cap.factorsAt n (u-coordinate n r) (v-coordinate n r) := by
  intro s hs
  obtain ⟨h0,h1,h2⟩ := mem_filter.mp hs
  obtain ⟨hp,_,_,hc⟩ := ambient_spec hl h0
  apply Cap.in_factors.mpr
  rw [← not_le,← coordinate_le hl hp.pos,← coordinate_le hl hp.pos]
  exact ⟨hp,by linarith only [h1],by linarith only [h2],hc⟩

lemma strip_sum {u v : ℝ} (hl : 0 < log n) (hu : 4994/10000 ≤ u)
    (hv : v ≤ right) (hv' : u ≤ v) (hr : r ∈ ambient n) (he : 0 ≤ ε)
    (h : ∀ t x : ℝ, 1/10 ≤ t → t ≤ x →
      ∑ s ∈ Cap.factorsAt n t x, Real.log s / (s:ℝ) ≤ (x-t+ε)*Real.log n) :
    ∑ s ∈ oneSide n u v r, coordinate n s*(s:ℝ)⁻¹ ≤ v-u+ε := by
  by_cases hx : (oneSide n u v r).Nonempty
  · obtain ⟨s,hs⟩ := hx
    have h0 := (strip_spec hl hr).mp (band_side hl hv hr hs)
    have h1 := h (u-coordinate n r) (v-coordinate n r) (by linarith only [hu,h0])
      (by linarith only [hv'])
    have h2 : ∑ s ∈ oneSide n u v r, log s / (s:ℝ) ≤
         ∑ s ∈ Cap.factorsAt n (u-coordinate n r) (v-coordinate n r), log s / (s:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (inside_sub hl r)
        (fun s _ _ => div_nonneg (log_natCast_nonneg s) (Nat.cast_nonneg s))
    rw [← mul_le_mul_iff_left₀ hl,Finset.sum_mul]
    refine (le_of_eq (sum_congr rfl ?_)).trans (le_trans h2 ?_)
    · intro s hs'
      rw [coordinate,div_eq_mul_inv,div_eq_mul_inv]
      field_simp
    · linarith only [h1]
  rw [not_nonempty_iff_eq_empty.mp hx,sum_empty]
  linarith

lemma band_log {u v : ℝ} (hl : 0 < log n) (hv : v ≤ right)
    (h : ∀ r ∈ ambient n,
      ∑ s ∈ oneSide n u v r, coordinate n s*(s:ℝ)⁻¹ ≤ ε) :
    ∑ p ∈ bandSet n u v, coordinate n p.2*((p.1:ℝ)⁻¹*(p.2:ℝ)⁻¹) ≤
      Anchor.harmonic (stripPrime n)*ε := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl;simp at hl)
  rw [bandSet,sum_filter,sum_product]
  have he (r : ℕ) :
      (∑ s ∈ ambient n, if u < coordinate n r + coordinate n s ∧
        coordinate n r + coordinate n s ≤ v then
        coordinate n s*((r:ℝ)⁻¹*(s:ℝ)⁻¹) else 0) =
      (r:ℝ)⁻¹ * ∑ s ∈ oneSide n u v r, coordinate n s*(s:ℝ)⁻¹ := by
    rw [← sum_filter,mul_sum]
    exact sum_congr rfl fun s _ => by ring
  change (∑ r ∈ ambient n, ∑ s ∈ ambient n, if u < coordinate n r + coordinate n s ∧
    coordinate n r + coordinate n s ≤ v then coordinate n s*((r:ℝ)⁻¹*(s:ℝ)⁻¹) else 0) ≤ _
  simp_rw [he]
  rw [← sum_subset (strip_sub hn),Anchor.harmonic,sum_mul]
  · exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (h r (strip_sub hn hr)) (by positivity)
  · intro r hr hx
    have hh : oneSide n u v r = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun ⟨s,hs⟩ => hx (band_side hl hv hr hs))
    rw [hh,sum_empty,mul_zero]

#print axioms strip_sum
#print axioms band_log

end ZwsAudit.Screened
end
