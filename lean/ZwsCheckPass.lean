import ZwsCheckDensity
import ZwsCheckSandwich

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! The same even integers pass the actual nine-term test and the
three diagonal correlations, with a uniform margin. -/

def simultaneous (N : ℕ) : Prop :=
  H N / 100 < both N ∧
  H N / 2000 < filteredNet 1 N ∧ priceBudget N < 2*filteredNet 1 N ∧
  (∀ t : ℝ, 0<t → t≤1/4 → H N/110 < lower N t ∧ priceBudget N < 2*lower N t) ∧
  threshold N < centralMass N

theorem pass_large :
    ∀ᶠ N : ℕ in evenInfinity, H N / 100 < both N → simultaneous N := by
  have v : ∀ᶠ N : ℕ in evenInfinity, 10 ≤ Real.log N :=
    (Sampling.log_nat_top.eventually (eventually_ge_atTop 10)).filter_mono inf_le_left
  filter_upwards [eventually_even_ge 1024,v,absolute_ceiling] with N n l a₀
  intro h
  have y := H_pos (show 1<N by omega)
  have v₁ := a₀.2
  have u : H N/2000 < filteredNet 1 N := by linarith only [old_improved n,v₁,y,h]
  have r : (1:ℝ) ≤ k N := by exact_mod_cast (show 1 ≤ k N from le_max_left ..)
  have b₀ : priceBudget N ≤ H N/312500 :=
    div_le_div_of_nonneg_left y.le (by norm_num) (by linarith)
  have g : priceBudget N < 2 * filteredNet 1 N := by linarith only [u,b₀,y]
  refine ⟨h,u,g,?_,filtered_reduction n l one_ne_zero g⟩
  intro t a₁ a₂
  have u₀ : 0 ≤ negativeMass N := sum_nonneg fun i _ => le_max_right ..
  have e₁ := pow_le_pow_left₀ a₁.le a₂ 4
  have e₂ := mul_le_mul_of_nonneg_right e₁ u₀
  have w : H N /110 < lower N t := by
    linarith only [y,h,v₁,e₂,(blend_bound n a₁ a₂).2]
  exact ⟨w,by linarith only [w,b₀,y]⟩

theorem positive_proportion :
    ∀ᶠ X : ℕ in atTop, ∃ S : Finset ℕ,
      (X:ℝ)/20000000 < S.card ∧
      ∀ N ∈ S, 6*X < N ∧ N ≤ 10*X ∧ Even N ∧ simultaneous N := by
  obtain ⟨d,e⟩ := eventually_even_iff.mp pass_large
  filter_upwards [positive_density,eventually_ge_atTop d] with X h a₀
  refine ⟨(abundant X).image (fun i => 2*i),?_,?_⟩
  · rwa [card_image_of_injective _ (fun i j eq => Nat.eq_of_mul_eq_mul_left (by decide : 0<2) eq)]
  · intro N hN
    obtain ⟨i,t,rfl⟩ := mem_image.mp hN
    obtain ⟨u,w⟩ := mem_filter.mp t
    have r₁ := mem_Ioc.mp u
    exact ⟨by omega,by omega,even_two_mul _,e _ (by omega) (even_two_mul _) w⟩

#print axioms pass_large
#print axioms positive_proportion

end ZwsAudit.Nine
end
