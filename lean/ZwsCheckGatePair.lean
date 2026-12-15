import ZwsCheckGateLoss

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Gate
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Slice ZwsAudit.Zero ZwsAudit.Balance
open PrimeSimplex MeasureTheory
open scoped Topology
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma reciprocal :
    (∫ x in Set.Icc (1/6:ℝ) (5/6), (x*(1-x))⁻¹) = 2 * log 5 := by
  have hh : (1:ℝ)/6 ≤ 5/6 := by norm_num
  have h₁ : IntervalIntegrable (fun x : ℝ => x⁻¹) volume (1/6) (5/6) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hh]
    exact continuousOn_id.inv₀ (fun x hx => ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1))
  have h₂ : IntervalIntegrable (fun x : ℝ => (1-x)⁻¹) volume (1/6) (5/6) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hh]
    exact (continuousOn_const.sub continuousOn_id).inv₀
      (fun x hx => ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hx.2 (by norm_num : (5:ℝ)/6 < 1))))
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hh]
  refine Eq.trans (b := ∫ x in (1/6:ℝ)..(5/6), x⁻¹ + (1-x)⁻¹)
    (intervalIntegral.integral_congr ?_) ?_
  · rw [Set.uIcc_of_le hh]
    intro x hx
    have hp : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    have hq : 0 < 1-x := sub_pos.mpr (lt_of_le_of_lt hx.2 (by norm_num))
    dsimp only
    field_simp
    ring
  · rw [intervalIntegral.integral_add h₁ h₂,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) 1,
      integral_inv_of_pos (by norm_num) (by norm_num),
      integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num
    ring

lemma pair_mass : weightedMass (plain (1/6)) (fun _ : Fin 1 → ℝ => (1:ℝ)) = log 5 := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  let I := Set.Icc (1/6:ℝ) (5/6)
  have eq : PrimeSimplex.region (plain (k:=1) (1/6)) = e ⁻¹' I := by
    ext w
    rw [region_iff]
    change ((∀ i, (1:ℝ)/6 ≤ w i) ∧ (∑ i, w i) ≤ 5/6) ↔ 1/6 ≤ w default ∧ w default ≤ 5/6
    rw [Fintype.sum_unique]
    exact and_congr ⟨fun h => h _,fun h i => by rwa [Subsingleton.elim i default]⟩ Iff.rfl
  have hr : (∫ u in e ⁻¹' I, Rack.integrand u) = 2 * log 5 := by
    have he : MeasurePreserving e volume volume := volume_preserving_funUnique _ _
    rw [← reciprocal,← integral_indicator measurableSet_Icc, ← he.integral_comp',
      ← integral_indicator (e.measurable measurableSet_Icc)]
    refine integral_congr_ae (ae_of_all _ ?_)
    intro u
    simp only [Set.indicator,Rack.product_eq,Fintype.prod_unique,Fintype.sum_unique,Set.mem_preimage]
    rfl
  rw [weightedMass,eq]
  simp only [one_mul]
  change (∫ u in e ⁻¹' I, Rack.integrand u) / ((1+1).factorial:ℝ) = _
  rw [hr]
  norm_num [Nat.factorial]

theorem two : rate 1 < 161/100 := by
  unfold rate
  rw [pair_mass]
  exact log_five_lt_d9.trans (by norm_num)

#print axioms reciprocal
#print axioms pair_mass
#print axioms two

end ZwsAudit.Gate
end
