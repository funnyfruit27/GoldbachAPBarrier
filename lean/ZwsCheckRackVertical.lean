import ZwsCheckRackPolys
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rack
set_option exponentiation.threshold 12000
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem vertical {A Y : Type} [MeasureSpace A] [MeasureSpace Y] [SigmaFinite (volume : Measure Y)]
    {S : Set A} {T : Set ℝ} {V : ℝ → Set Y} {F : A → ℝ}
    {e : (ℝ × Y) ≃ᵐ A} (he : MeasurePreserving e volume volume)
    (hs : MeasurableSet S) (hi : IntegrableOn F S)
    (ht : MeasurableSet T) (hv : ∀ x ∈ T, MeasurableSet (V x))
    (hm : ∀ x y, e (x,y) ∈ S ↔ x ∈ T ∧ y ∈ V x) :
    (∫ w in S, F w) = ∫ x in T, ∫ y in V x, F (e (x,y)) := by
  have hh := he.integrable_comp_of_integrable ((integrable_indicator_iff hs).mpr hi)
  rw [← integral_indicator hs, ← he.integral_comp', ← integral_indicator ht,
    Measure.volume_eq_prod, integral_prod (fun p : ℝ × Y => S.indicator F (e p)) hh]
  refine integral_congr_ae (ae_of_all _ ?_)
  intro x
  by_cases hx : x ∈ T
  · rw [Set.indicator_of_mem hx, ← integral_indicator (hv _ hx)]
    refine integral_congr_ae (ae_of_all _ ?_)
    intro y
    simp only [Set.indicator,hm,hx,true_and]
  · rw [Set.indicator_of_notMem hx]
    simp [Set.indicator,hm,hx]

def tri (c : ℝ) := {v : Fin 2 → ℝ | 1/5 ≤ v 0 ∧ 1/5 ≤ v 1 ∧ v 0 + v 1 ≤ c}

lemma tri_closed (c : ℝ) : IsClosed (tri c) :=
by
  change IsClosed ({v : Fin 2 → ℝ | 1/5 ≤ v 0} ∩
    ({v | 1/5 ≤ v 1} ∩ {v | v 0 + v 1 ≤ c}))
  exact (isClosed_le continuous_const (continuous_apply 0)).inter
    ((isClosed_le continuous_const (continuous_apply 1)).inter
      (isClosed_le (f:=fun v : Fin 2 → ℝ => v 0 + v 1) (by fun_prop) continuous_const))

lemma tri_compact (c : ℝ) : IsCompact (tri c) := by
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a:=fun _ : Fin 2 => (1:ℝ)/5) (b:=fun _ => c)) (tri_closed c)
  intro v hv
  obtain ⟨h₀,h₁,h⟩ := hv
  exact ⟨Fin.forall_fin_two.mpr ⟨h₀,h₁⟩,Fin.forall_fin_two.mpr ⟨by linarith,by linarith⟩⟩

lemma on_tri {c : ℝ} {F : (Fin 2 → ℝ) → ℝ} (hF : Continuous F) :
    (∫ w in tri c, F w) =
      ∫ x in Set.Icc (1/5) (c-1/5), ∫ y in Set.Icc (1/5) (c-x), F ![x,y] := by
  apply vertical (V:=fun x => Set.Icc (1/5) (c-x))
    ((volume_preserving_finTwoArrow ℝ).symm _) (tri_closed c).measurableSet
    (hF.continuousOn.integrableOn_compact (tri_compact c)) measurableSet_Icc
    (fun _ _ => measurableSet_Icc)
  intro x y
  change 1/5 ≤ x ∧ 1/5 ≤ y ∧ x+y ≤ c ↔
    (1/5 ≤ x ∧ x ≤ c-1/5) ∧ (1/5 ≤ y ∧ y ≤ c-x)
  constructor
  · rintro ⟨h₀,h₁,h⟩
    exact ⟨⟨h₀,by linarith⟩,h₁,by linarith⟩
  · rintro ⟨⟨h₀,_⟩,h₁,h⟩
    exact ⟨h₀,h₁,by linarith⟩

#print axioms vertical
#print axioms tri_compact
#print axioms on_tri

end ZwsAudit.Rack
end
