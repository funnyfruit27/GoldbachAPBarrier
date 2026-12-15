import ZwsCheckRackVertical

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rack
set_option exponentiation.threshold 12000
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def tet : Set (Fin 3 → ℝ) :=
  Set.Ici (fun _ => (1:ℝ)/5) ∩ {v | (∑ i, v i) ≤ 4/5}

lemma tet_iff (v : Fin 3 → ℝ) :
    v ∈ tet ↔ (1/5 ≤ v 0 ∧ 1/5 ≤ v 1 ∧ 1/5 ≤ v 2) ∧ v 0+v 1+v 2 ≤ 4/5 := by
  change ((∀ i, 1/5 ≤ v i) ∧ _ ) ↔ _
  rw [Fin.forall_fin_succ,Fin.forall_fin_two]
  simp [Fin.sum_univ_succ,add_assoc]

lemma tet_compact : IsCompact tet := by
  have hc : IsClosed tet :=
    isClosed_Ici.inter (isClosed_le (f:=fun v : Fin 3 → ℝ => ∑ i, v i) (by fun_prop)
      continuous_const)
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a:=fun _ : Fin 3 => (1:ℝ)/5) (b:=fun _ => 4/5)) hc
  intro v hv
  refine ⟨hv.1,?_⟩
  intro i
  exact le_trans (single_le_sum (f:=v) (fun j _ => le_trans (by norm_num) (hv.1 j))
    (mem_univ i)) hv.2

lemma roof_cont : Continuous (fun w : Fin 2 → ℝ => roof (w 0) (w 1)) := by
  unfold roof coeff
  fun_prop

lemma roof_exact : (∫ w in tri (4/5), roof (w 0) (w 1)) = 100/39 := by
  rw [on_tri roof_cont,show (4:ℝ)/5-1/5=3/5 by norm_num]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Icc ?_) three_outer
  intro x hx
  exact three_inner hx.2

lemma tri_measure {x : ℝ} (hx : x ≤ 2/5) :
    (∫ _ in tri (4/5-x), (1:ℝ)) = section4 x := by
  rw [on_tri continuous_const, show (4:ℝ)/5-x-1/5=3/5-x by ring]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Icc ?_) (four_inner hx)
  intro y hy
  have ht : (1:ℝ)/5 ≤ 4/5-x-y := by linarith [hy.2]
  dsimp only
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

lemma tet_measure : (∫ _ in tet, (1:ℝ)) = 1/750 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ 0
  have hm (x : ℝ) (y : Fin 2 → ℝ) :
      e.symm (x,y) ∈ tet ↔ x ∈ Set.Icc (1/5:ℝ) (2/5) ∧ y ∈ tri (4/5-x) := by
    have hw : e.symm (x,y) = Fin.cons x y := by
      change (0 : Fin 3).insertNth (α:=fun _ => ℝ) x y = _
      exact Fin.insertNth_zero _ _
    rw [hw,tet_iff]
    change (1/5 ≤ x ∧ 1/5 ≤ y 0 ∧ 1/5 ≤ y 1) ∧ x+y 0+y 1 ≤ 4/5 ↔
      (1/5 ≤ x ∧ x ≤ 2/5) ∧ (1/5 ≤ y 0 ∧ 1/5 ≤ y 1 ∧ y 0+y 1 ≤ 4/5-x)
    constructor
    · rintro ⟨⟨h₀,h₁,h₂⟩,h⟩
      exact ⟨⟨h₀,by linarith⟩,h₁,h₂,by linarith⟩
    · rintro ⟨⟨h₀,_⟩,h₁,h₂,h⟩
      exact ⟨⟨h₀,h₁,h₂⟩,by linarith⟩
  rw [vertical (he.symm e) tet_compact.measurableSet
    (F:=fun _ => (1:ℝ)) (V:=fun x => tri (4/5-x))
    (continuous_const.continuousOn.integrableOn_compact tet_compact)
    measurableSet_Icc (fun _ _ => (tri_closed _).measurableSet) hm]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Icc ?_) four_outer
  intro x hx
  exact tri_measure hx.2

#print axioms tet_iff
#print axioms tet_compact
#print axioms roof_exact
#print axioms tri_measure
#print axioms tet_measure

end ZwsAudit.Rack
end
