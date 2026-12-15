import ZwsCheckPlenty
import ZwsCheckObstruction

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! The excess already occurs on many distinct even moduli. -/

theorem many_moduli :
    ∀ᶠ X : ℕ in atTop, ∃ S : Finset ℕ, (X:ℝ)/(500*Real.log X) < S.card ∧
      ∀ N ∈ S, 6*X<N ∧ N≤10*X ∧ Even N ∧ saturated N := by
  filter_upwards [thick_eventually,abundance,eventually_ge_atTop 1024] with X z v h
  refine ⟨(selected X).image (fun i => 2*i),?_,?_⟩
  · rwa [card_image_of_injective _ (fun i j eq => Nat.eq_of_mul_eq_mul_left (by decide : 0<2) eq)]
  · intro N hN
    obtain ⟨i,t,rfl⟩ := mem_image.mp hN
    obtain ⟨w,q⟩ := mem_filter.mp t
    have r₁ := mem_Ioc.mp w
    have n : 1024 ≤ 2*i := by omega
    refine ⟨by omega,by omega,even_two_mul _,amplified n
      (W:=rows X (2*i)) (fun _ u => pass_once n (by omega) z u) ?_⟩
    simpa only [Nat.cast_mul,Nat.cast_ofNat,rich] using q

#print axioms many_moduli

end ZwsAudit
end
