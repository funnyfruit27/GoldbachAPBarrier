import ZwsCheckPrimeMarkLawAvg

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

variable [NeZero M] [NeZero d]

lemma avg_unit_val (hd : d ∣ M) (f : ZMod d → ℝ) :
    (∑ x : (ZMod M)ˣ, f (ZMod.castHom hd (ZMod d) (x:ZMod M)))/(M.totient:ℝ) =
      (∑ x : (ZMod d)ˣ, f x)/(d.totient:ℝ) := by
  have hh := avg_units hd (fun x => f (x:ZMod d))
  exact hh

lemma MarkLaw.reduce (w : MarkLaw n M L T) (hd : d ∣ M) (f : ZMod d → ZMod d → ℝ) :
    w.avg (fun x _ _ => f (ZMod.castHom hd (ZMod d) x)
      (ZMod.castHom hd (ZMod d) ((n:ZMod M)-x))) =
      (∑ x : ZMod d, f x ((n:ZMod d)-x))/(d:ℝ) := by
  simp only [map_sub,map_natCast]
  rw [w.uniform]
  exact avg_residue hd (fun x => f x ((n:ZMod d)-x))

theorem MarkLaw.reduce_left (w : MarkLaw n M L T) (hl : 0 < L) (hd : d ∣ M)
    (f : ZMod d → ZMod d → ℝ) :
    w.avg (fun x a _ => primeMark L a * f (ZMod.castHom hd (ZMod d) x)
      (ZMod.castHom hd (ZMod d) ((n:ZMod M)-x))) =
      (∑ u : (ZMod d)ˣ, f u ((n:ZMod d)-u))/(d.totient:ℝ) := by
  simp only [map_sub,map_natCast]
  rw [w.left_weight hl]
  exact avg_unit_val hd (fun x => f x ((n:ZMod d)-x))

theorem MarkLaw.reduce_right (w : MarkLaw n M L T) (ht : 0 < T) (hd : d ∣ M)
    (f : ZMod d → ZMod d → ℝ) :
    w.avg (fun x _ b => primeMark T b * f (ZMod.castHom hd (ZMod d) x)
      (ZMod.castHom hd (ZMod d) ((n:ZMod M)-x))) =
      (∑ u : (ZMod d)ˣ, f ((n:ZMod d)-u) u)/(d.totient:ℝ) := by
  have hh := w.right_weight ht (fun x => f ((n:ZMod d) - ZMod.castHom hd (ZMod d) x)
    (ZMod.castHom hd (ZMod d) x))
  simp only [map_sub,map_natCast,sub_sub_cancel] at hh ⊢
  rw [hh]
  exact avg_unit_val hd (fun x => f ((n:ZMod d)-x) x)

def MarkLaw.jointMass (w : MarkLaw n M L T) :=
  w.avg (fun _ a b => primeMark L a * primeMark T b)

lemma MarkLaw.joint_expand (w : MarkLaw n M L T) :
    w.jointMass = (∑ x, w.mass x true true * (L*T))/(M:ℝ) := by
  simp [MarkLaw.jointMass,MarkLaw.avg,primeMark]

lemma MarkLaw.joint_vanish (w : MarkLaw n M L T) (hw : w.avoids) :
    w.jointMass = 0 := by
  rw [w.joint_expand]
  simp [show ∀ x, w.mass x true true = 0 from hw]

#print axioms avg_unit_val
#print axioms MarkLaw.reduce
#print axioms MarkLaw.reduce_left
#print axioms MarkLaw.reduce_right
#print axioms MarkLaw.joint_expand
#print axioms MarkLaw.joint_vanish

end ZwsAudit.PrimeMark
end
