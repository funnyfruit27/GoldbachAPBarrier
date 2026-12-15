import ZwsCheckPrimeMarkVeilEdge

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

/-- Finite linear combinations of periodic functions, optionally times ONE of the
    two unit indicators. Coefficients may be of either sign and of arbitrary size. -/
inductive Solo (n M : ℕ) [NeZero M] (Q : ℕ) : (ZMod M → ℝ) → Prop
  | zero : Solo n M Q (fun _ => 0)
  | plain {d : ℕ} [NeZero d] (hd : d ∣ M) (hc : d ≤ Q) (f : ZMod d → ℝ) :
      Solo n M Q (fun x => f (ZMod.castHom hd (ZMod d) x))
  | left {d : ℕ} [NeZero d] (hd : d ∣ M) (hc : d ≤ Q) (f : ZMod d → ℝ) :
      Solo n M Q (fun x => unitFlag x * f (ZMod.castHom hd (ZMod d) x))
  | right {d : ℕ} [NeZero d] (hd : d ∣ M) (hc : d ≤ Q) (f : ZMod d → ℝ) :
      Solo n M Q (fun x => unitFlag ((n:ZMod M)-x) * f (ZMod.castHom hd (ZMod d) x))
  | add {f g : ZMod M → ℝ} (hf : Solo n M Q f) (hg : Solo n M Q g) :
      Solo n M Q (fun x => f x + g x)
  | scale {f : ZMod M → ℝ} (c : ℝ) (hf : Solo n M Q f) :
      Solo n M Q (fun x => c*f x)

lemma dual_left (h : BandData n α θ m) [NeZero d] (hd : d ∣ lawMod n α)
    (hc : ShelfTest n α θ m d) (f : ZMod d → ℝ) :
    (∑ x : ZMod (lawMod n α), unitFlag x * f (ZMod.castHom hd (ZMod d) x) *
      rawProduct n α θ m true x) = 0 := by
  rw [← marked_cancels h hd hc f]
  let g (x : ZMod (lawMod n α)) := f (ZMod.castHom hd (ZMod d) x) * rawProduct n α θ m true x
  refine Eq.trans ?_ (Eq.trans (sum_unit_only g) ?_)
  · refine sum_congr rfl fun x _ => ?_
    by_cases hx : IsUnit x <;> simp [unitFlag,hx,g]
  refine sum_congr rfl fun x _ => ?_
  unfold g unitProbe twinVal
  rw [← rawProduct_flip n α θ m x,rawProduct_right h x.isUnit]

lemma dual_right (h : BandData n α θ m) [NeZero d] (hd : d ∣ lawMod n α)
    (hc : ShelfTest n α θ m d) (f : ZMod d → ℝ) :
    (∑ x : ZMod (lawMod n α), unitFlag ((n:ZMod (lawMod n α))-x) *
      f (ZMod.castHom hd (ZMod d) x) * rawProduct n α θ m true x) = 0 := by
  rw [← (Equiv.subLeft (n:ZMod (lawMod n α))).sum_comp]
  simpa only [Equiv.subLeft_apply,sub_sub_cancel,map_sub,map_natCast,rawProduct_flip] using
    dual_left h hd hc (fun r => f ((n:ZMod d)-r))

lemma dual_unit (h : BandData n α θ m) (x : ZMod (lawMod n α)) :
    doubleSpot n x * rawProduct n α θ m true x = doubleSpot n x := by
  by_cases hx : IsUnit x
  · by_cases hy : IsUnit ((n:ZMod (lawMod n α))-x)
    · rw [←rawProduct_flip n α θ m x,rawProduct_right h hx,←rawProduct_right h hx false,
        rawProduct_left h hy,mul_one]
    simp [doubleSpot,unitFlag,hy]
  simp [doubleSpot,unitFlag,hx]

#print axioms dual_left
#print axioms dual_right
#print axioms dual_unit

end ZwsAudit.PrimeMark
end
