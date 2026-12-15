import ZwsCheckLabels
import ZwsCheckOverlap

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}
open SpectralChen.Sampling
variable {X i s : ℕ}
/-! All constructed rows lie inside the exact narrow window. Both distinct factors
are strictly beyond the support where the four weights can tell them apart. -/

def thick (X : ℕ) := ∀ r∈factors X, (10*X)^2 < r^5

theorem thick_eventually : ∀ᶠ X : ℕ in atTop, thick X := by
  have u : Tendsto (fun X : ℕ => (X:ℝ)^(1/20:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [u.eventually (eventually_ge_atTop 100)] with X h
  intro r z
  have k₀ : (10*(X:ℝ))^2 < (r:ℝ)^5 := by
    calc
      _ = (X:ℝ)^2*100 := by ring
      _ ≤ (X:ℝ)^2 * (X:ℝ)^(1/20:ℝ) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = ((X:ℝ)^lo)^5 := by
        have a₁ : 0 ≤ (X:ℝ) := by positivity
        rw [←Real.rpow_natCast (X:ℝ) 2,←Real.rpow_add_of_nonneg a₁
          (by positivity) (by positivity),←Real.rpow_natCast ((X:ℝ)^lo) 5,←Real.rpow_mul a₁]
        congr 1
        norm_num [lo]
      _ < _ := pow_lt_pow_left₀ (factor_spec z).2.1 (by positivity) (by decide)
  exact_mod_cast k₀

theorem narrow (v : m∈rows X N) :
    N-m ∈ box (X:ℝ) ∧ m∈middle N ∧
    ∃ r s : ℕ, r∈factors X ∧ r.Prime ∧ s.Prime ∧ r<s ∧ m=r*s := by
  obtain ⟨w,g⟩ := mem_filter.mp v
  obtain ⟨x₁,x₂,r,s,z,h,j,u,f⟩ := clean w
  obtain ⟨hp,t₁,t₂⟩ := box_nat g
  have h₁ := h.two_le
  have r₀ : r < N-m := by
    have a₀ := root_bound z
    have a₁ : r ≤ r^2 := Nat.le_self_pow (by decide) r
    omega
  have s₀ : s < N-m := by
    have : 2*s ≤ m := by rw [f];exact Nat.mul_le_mul_right s h₁
    omega
  have cop : m.Coprime N := by
    apply (Nat.coprime_self_sub_left (show m≤N by omega)).mp
    have e₀ : ¬ N-m ∣ m := by
      intro d
      have d' : N-m ∣ r*s := d.trans (dvd_of_eq f)
      rcases hp.dvd_mul.mp d' with w|w
      · exact r₀.not_ge (Nat.le_of_dvd h.pos w)
      · exact s₀.not_ge (Nat.le_of_dvd j.pos w)
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro d
    have u' : N-m ∣ N-(N-m) := Nat.dvd_sub d (dvd_refl _)
    rw [Nat.sub_sub_self (show m ≤ N by omega)] at u'
    exact e₀ u'
  refine ⟨g,mem_filter.mpr ⟨mem_center.mpr ⟨by omega,by omega,by omega,cop⟩,
      by omega,by omega⟩,r,s,z,h,j,u,f⟩

#print axioms thick_eventually
#print axioms narrow

end ZwsAudit
end
