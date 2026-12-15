import ZwsCheckPrimeMarkLawCutoff

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma avg_lift_equiv {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (fn : ι → κ) (act : κ → κ → κ)
    (h1 : ∀ y, ∃ e : ι ≃ ι, ∀ i, fn (e i) = act y (fn i))
    (h2 : ∀ x, ∃ e : κ ≃ κ, ∀ y, e y = act y x) (f : κ → ℝ) :
    (∑ i, f (fn i))/(Fintype.card ι:ℝ) = (∑ x, f x)/(Fintype.card κ:ℝ) := by
  have ht (y : κ) : ∑ i, f (act y (fn i)) = ∑ i, f (fn i) := by
    obtain ⟨e,he⟩ := h1 y
    simpa only [he] using e.sum_comp (fun i => f (fn i))
  have hu (i : ι) : ∑ y, f (act y (fn i)) = ∑ y, f y := by
    obtain ⟨e,he⟩ := h2 (fn i)
    simpa only [he] using e.sum_comp f
  have hh := sum_comm (s:=univ) (t:=univ) (f:=fun (y : κ) (i : ι) => f (act y (fn i)))
  simp only [ht,hu,sum_const,card_univ,nsmul_eq_mul] at hh
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linarith only [hh]

lemma avg_residue [NeZero M] [NeZero d] (hd : d ∣ M) (f : ZMod d → ℝ) :
    (∑ x : ZMod M, f (ZMod.castHom hd (ZMod d) x))/(M:ℝ) =
      (∑ x : ZMod d, f x)/(d:ℝ) := by
  have hh := avg_lift_equiv (ZMod.castHom hd (ZMod d)) (· + ·) (by
    intro y
    obtain ⟨z,rfl⟩ := ZMod.castHom_surjective hd y
    exact ⟨Equiv.addLeft z,fun x => map_add _ z x⟩)
    (fun x => ⟨Equiv.addRight x,fun y => rfl⟩) f
  simpa only [ZMod.card] using hh

lemma avg_units [NeZero M] [NeZero d] (hd : d ∣ M) (f : (ZMod d)ˣ → ℝ) :
    (∑ x : (ZMod M)ˣ, f (ZMod.unitsMap hd x))/(M.totient:ℝ) =
      (∑ x : (ZMod d)ˣ, f x)/(d.totient:ℝ) := by
  have hh := avg_lift_equiv (ZMod.unitsMap hd) (· * ·) (by
    intro y
    obtain ⟨z,rfl⟩ := ZMod.unitsMap_surjective hd y
    exact ⟨Equiv.mulLeft z,fun x => map_mul _ z x⟩)
    (fun x => ⟨Equiv.mulRight x,fun y => rfl⟩) f
  simpa only [ZMod.card_units_eq_totient] using hh

lemma sum_unit_only [NeZero M] (f : ZMod M → ℝ) :
    (∑ x : ZMod M, if IsUnit x then f x else 0) = ∑ x : (ZMod M)ˣ, f x := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun x _ => (x:ZMod M)) (fun x _ => mem_filter.mpr ⟨mem_univ _,x.isUnit⟩)
    (fun _ _ _ _ h => Units.ext h) ?_ (fun _ _ => rfl)
  intro x hx
  have ht := (mem_filter.mp hx).2
  exact ⟨ht.unit,mem_univ _,ht.unit_spec⟩

#print axioms avg_lift_equiv
#print axioms avg_residue
#print axioms avg_units
#print axioms sum_unit_only

end ZwsAudit.PrimeMark
end
