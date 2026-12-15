import ZwsCheckGateRegion

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Gate
set_option exponentiation.threshold 12000
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

/-- One step of the exact polynomial moment calculation on the restricted simplex. -/
theorem moment_step (d r : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    moment (d+1) r s =
      ∫ t in Set.Icc (0:ℝ) s, (1 + 6*(s-t))^r * moment d r t := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ 0
  have eq (x : ℝ) (y : Fin d → ℝ) : e.symm (x,y) = Fin.cons x y := by
    change (0 : Fin (d+1)).insertNth (α:=fun _ => ℝ) x y = _
    exact Fin.insertNth_zero _ _
  have hm (x : ℝ) (y : Fin d → ℝ) :
      e.symm (x,y) ∈ body (d+1) s ↔ x ∈ Set.Icc (1/6) (s+1/6) ∧ y ∈ body d (s+1/6-x) := by
    rw [eq,split_body]
  have hc := compact_body (d+1) s
  rw [moment,Rack.vertical (he.symm e) hc.measurableSet
    (F:=fun w => volumeFactor s w ^ r) (V:=fun x => body d (s+1/6-x))
    (((cont_factor s).pow r).continuousOn.integrableOn_compact hc)
    measurableSet_Icc (fun _ _ => (compact_body _ _).measurableSet) hm]
  let F := fun t : ℝ => (1 + 6*(s-t))^r * moment d r t
  refine Eq.trans (b := ∫ x in Set.Icc (1/6) (s+1/6), F (s+1/6-x))
    (setIntegral_congr_fun measurableSet_Icc ?_) ?_
  · intro x _
    simp only [eq,split_factor,mul_pow,integral_const_mul]
    unfold F moment
    rw [show 1+6*(s-(s+1/6-x))=6*x by ring, mul_pow]
  · rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_left F (s+1/6),sub_self,add_sub_cancel_right,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hs]

#print axioms moment_step

end ZwsAudit.Gate
end
