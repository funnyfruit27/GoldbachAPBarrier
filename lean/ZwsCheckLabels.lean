import ZwsCheckVolume

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}
open SpectralChen.Sampling
variable {X i s : ℕ}
/-! Pair the prime box with the disjoint union of product boxes. -/

def rows (X N : ℕ) := (products X).filter fun m => N-m ∈ box X
def halves (X : ℕ) := Finset.Ioc (3*X) (5*X)

theorem box_nat (z : p ∈ box (X:ℝ)) : p.Prime ∧ 3*X < p ∧ p ≤ 5*X := by
  obtain ⟨g,v,u⟩ := (in_box (by positivity)).mp z
  exact ⟨g,by exact_mod_cast v,by exact_mod_cast u⟩

theorem large (n : 1 < X) (h : r∈factors X) :
    2 < r ∨ X < 8 := by
  by_cases u : X < 8
  · exact .inr u
  have y₁ : (1:ℝ) < X := by exact_mod_cast n
  have v₁ : (8:ℝ) ≤ X := by exact_mod_cast le_of_not_gt u
  have r₁ := (factor_spec h).2.1
  have f : (2:ℝ) ≤ (X:ℝ)^lo := by
    calc
      _ = (8:ℝ)^(1/3:ℝ) := by
        rw [show (8:ℝ) = 2^(3:ℝ) by norm_num [show (3:ℝ) = ((3:ℕ):ℝ) from rfl,Real.rpow_natCast],
          ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
      _ ≤ (X:ℝ)^(1/3:ℝ) := Real.rpow_le_rpow (by norm_num) v₁ (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le y₁.le (by norm_num [lo])
  exact .inl (by exact_mod_cast f.trans_lt r₁)

theorem enter (n : 8 ≤ X) (g : p ∈ box (X:ℝ)) (h : m ∈ products X) :
    ∃ i ∈ halves X, p+m=2*i := by
  obtain ⟨a₁,b₁,c₁⟩ := box_nat g
  obtain ⟨t₁,z₁,r,s,w,q₁,q₂,j,k₁⟩ := clean h
  have pr := (large (by omega) w).resolve_right (not_lt_of_ge n)
  have a₂ : Odd p := a₁.odd_of_ne_two (by omega)
  have m₂ : Odd m := k₁.symm ▸ (q₁.odd_of_ne_two (by omega)).mul (q₂.odd_of_ne_two (by omega))
  obtain ⟨i,f⟩ := a₂.add_odd m₂
  exact ⟨i,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩

theorem row_sum (n : 8 ≤ X) :
    (∑ i ∈ halves X, ((rows X (2*i)).card:ℝ)) = (box X).card * ((products X).card:ℝ) := by
  have f : ∀ i : ℕ, (rows X (2*i)).card =
      ∑ p ∈ box (X:ℝ), ∑ m ∈ products X, if p+m=2*i then (1:ℕ) else 0 := by
    intro i
    rw [sum_comm]
    unfold rows
    rw [card_filter]
    refine sum_congr rfl fun m hm => ?_
    have t := (clean hm).1
    symm
    by_cases k₁ : 2*i-m ∈ box (X:ℝ)
    · rw [ite_eq_left k₁,sum_eq_single_of_mem (2*i-m) k₁]
      · have z := (box_nat k₁).2.1
        exact ite_eq_left (show 2*i-m+m=2*i by omega)
      · intro p _ j
        exact ite_eq_right (by omega)
    · rw [ite_eq_right k₁]
      apply sum_eq_zero
      intro p hp
      apply ite_eq_right
      intro he
      exact k₁ (by rw [show 2*i-m=p by omega];exact hp)
  have u : (∑ i ∈ halves X, (rows X (2*i)).card) = (box X).card * (products X).card := by
    simp_rw [f]
    rw [sum_comm]
    have e₁ : ∀ p∈box (X:ℝ), (∑ i ∈ halves X, ∑ m ∈ products X,
        if p+m=2*i then (1:ℕ) else 0) = (products X).card := by
      intro p hp
      rw [sum_comm]
      trans ∑ _m ∈ products X, (1:ℕ)
      · refine sum_congr rfl fun m hm => ?_
        obtain ⟨i,hi,w⟩ := enter n hp hm
        rw [sum_eq_single_of_mem i hi,ite_eq_left w]
        exact fun j _ h => ite_eq_right (by omega)
      · simp
    rw [sum_congr rfl e₁]
    simp
  exact_mod_cast u

#print axioms row_sum

end ZwsAudit
end
