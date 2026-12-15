import ZwsCheckBand

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! Count genuine primes in one box and in the large factor box. -/
open SpectralChen.Sampling
def box (x : ℝ) := Nat.primesLE ⌊5*x⌋₊ \ Nat.primesLE ⌊3*x⌋₊

theorem in_box (h : 0 ≤ x) :
    p ∈ box x ↔ p.Prime ∧ 3*x < p ∧ (p:ℝ) ≤ 5*x := by
  have ht : 0 ≤ 3*x := by positivity
  have hf : 0 ≤ 5*x := by positivity
  have r₀ : p ∈ Nat.primesLE ⌊5*x⌋₊ ↔ (p:ℝ) ≤ 5*x ∧ p.Prime :=
    Nat.mem_primesLE.trans (and_congr (Nat.le_floor_iff hf) Iff.rfl)
  have l₀ : p ∈ Nat.primesLE ⌊3*x⌋₊ ↔ (p:ℝ) ≤ 3*x ∧ p.Prime :=
    Nat.mem_primesLE.trans (and_congr (Nat.le_floor_iff ht) Iff.rfl)
  constructor
  · intro u
    obtain ⟨v,w⟩ := mem_sdiff.mp u
    obtain ⟨j,k⟩ := r₀.mp v
    exact ⟨k,lt_of_not_ge (fun t₀ => w (l₀.mpr ⟨t₀,k⟩)),j⟩
  · rintro ⟨j,k,w⟩
    exact mem_sdiff.mpr ⟨r₀.mpr ⟨w,j⟩,fun l => k.not_ge (l₀.mp l).1⟩

theorem size (hx : 0 ≤ x) :
    ((box x).card:ℝ) =
      (Nat.primeCounting ⌊5*x⌋₊:ℝ) - (Nat.primeCounting ⌊3*x⌋₊:ℝ) := by
  have h : Nat.primesLE ⌊3*x⌋₊ ⊆ Nat.primesLE ⌊5*x⌋₊ := by
    intro i u
    obtain ⟨v,w⟩ := Nat.mem_primesLE.mp u
    exact Nat.mem_primesLE.mpr ⟨v.trans (Nat.floor_mono (by linarith)),w⟩
  rw [box,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]
  simp only [Nat.primesLE_card_eq_primeCounting]

theorem supply :
    ∀ᶠ x : ℝ in atTop, 19/10*x ≤ (box x).card * Real.log x := by
  have w := (count_scaled (by norm_num : (0:ℝ)<5)).sub (count_scaled (by norm_num : (0:ℝ)<3))
  filter_upwards [w.eventually (Ioi_mem_nhds (by norm_num : (19:ℝ)/10 < 5-3)),
      eventually_gt_atTop 0] with x h g
  rw [size g.le,sub_mul]
  apply le_of_lt
  apply (lt_div_iff₀ g).mp
  rw [sub_div]
  exact h

#print axioms supply

end ZwsAudit
end
