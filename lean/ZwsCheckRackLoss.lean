import ZwsCheckRackSolid
import ZwsCheckSliceTotal

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rack
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Slice ZwsAudit.Zero ZwsAudit.Balance
open PrimeSimplex MeasureTheory
open scoped Topology
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma region_iff (w : Fin d → ℝ) :
    w ∈ PrimeSimplex.region (plain (1/5)) ↔
      (∀ i, 1/5 ≤ w i) ∧ (∑ i, w i) ≤ 4/5 := by
  change plain (1/5) (lift w) ↔ _
  rw [plain_iff]
  constructor
  · rintro ⟨h,_⟩
    refine ⟨fun i => by simpa only [lift_cast] using h i.castSucc,?_⟩
    have hl := h (Fin.last d)
    rw [lift_last] at hl
    linarith
  · rintro ⟨h,hs⟩
    refine ⟨?_,lift_sum w⟩
    intro i
    induction i using Fin.lastCases with
    | last => rw [lift_last]; linarith
    | cast i => rw [lift_cast]; exact h i

def integrand (w : Fin d → ℝ) := (∏ i, lift w i)⁻¹

lemma ints {s : Set (Fin d → ℝ)} (h : s = PrimeSimplex.region (plain (1/5)))
    (hs : IsCompact s) : IntegrableOn integrand s := by
  refine ContinuousOn.integrableOn_compact hs ?_
  have hc : Continuous (fun w : Fin d → ℝ => ∏ i, lift w i) :=
    continuous_finsetProd _ (fun i _ => lift_cont i)
  refine hc.continuousOn.inv₀ ?_
  intro w hw
  rw [h] at hw
  have hj := (plain_iff (δ:=1/5) (lift w)).mp hw
  exact (prod_pos fun i _ => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/5) (hj.1 i)).ne'

lemma product_eq (w : Fin d → ℝ) :
    integrand w = ((∏ i, w i)*(1-∑ i, w i))⁻¹ := by
  rw [integrand,Fin.prod_univ_castSucc]
  simp only [lift_cast,lift_last]

lemma triple_loss :
    weightedMass (plain (1/5)) (fun _ : Fin 2 → ℝ => (1:ℝ)) ≤ 50/117 := by
  have he : tri (4/5) = PrimeSimplex.region (plain (k:=2) (1/5)) := by
    ext v
    rw [region_iff]
    simp [tri,Fin.sum_univ_two,Fin.forall_fin_two,and_assoc]
  have hu : (∫ w in tri (4/5), integrand w) ≤ 100/39 := by
    rw [← roof_exact]
    refine setIntegral_mono_on (ints he (tri_compact _))
      (roof_cont.continuousOn.integrableOn_compact (tri_compact _)) (tri_closed _).measurableSet ?_
    intro v hv
    obtain ⟨h₀,h₁,h⟩ := hv
    rw [product_eq, Fin.prod_univ_two, Fin.sum_univ_two,← sub_sub]
    exact roof_bound h₀ h₁ h
  unfold weightedMass
  simp only [one_mul, ← he]
  exact le_trans (div_le_div_of_nonneg_right hu (by positivity)) (by norm_num [Nat.factorial])

lemma quadruple_loss :
    weightedMass (plain (1/5)) (fun _ : Fin 3 → ℝ => (1:ℝ)) ≤ 5/288 := by
  have he : tet = PrimeSimplex.region (plain (k:=3) (1/5)) := by
    ext v
    exact (region_iff v).symm
  have hu : (∫ w in tet, integrand w) ≤ (625/2)*(1/750) := by
    rw [← tet_measure, ← integral_const_mul]
    refine setIntegral_mono_on (ints he tet_compact)
      (continuous_const.continuousOn.integrableOn_compact tet_compact) tet_compact.measurableSet ?_
    intro v hv
    obtain ⟨⟨h₀,h₁,h₂⟩,h⟩ := (tet_iff v).mp hv
    rw [product_eq]
    simpa [Fin.prod_univ_succ,Fin.sum_univ_succ,sub_sub,mul_assoc,add_assoc] using
      cell_bound h₀ h₁ h₂ h
  unfold weightedMass
  simp only [one_mul, ← he]
  exact le_trans (div_le_div_of_nonneg_right hu (by positivity)) (by norm_num [Nat.factorial])

#print axioms region_iff
#print axioms ints
#print axioms triple_loss
#print axioms quadruple_loss

end ZwsAudit.Rack
end
