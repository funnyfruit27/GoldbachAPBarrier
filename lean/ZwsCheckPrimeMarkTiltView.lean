import ZwsCheckPrimeMarkTiltCell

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

variable [NeZero M] [NeZero d] {𝒟 : ℕ → Prop}

lemma Tracks.weight {a : ZMod M → ℝ} (h : Tracks 𝒟 L a) (hl : 0 < L)
    (hd : d ∣ M) (hc : 𝒟 d) (f : ZMod d → ℝ) :
    (∑ x, a x * (L*f (ZMod.castHom hd (ZMod d) x)))/(M:ℝ) =
      (∑ u : (ZMod d)ˣ, f u)/(d.totient:ℝ) := by
  rw [h.2 d hd hc (fun y => L*f y),chance_avg hl (fun x => f (ZMod.castHom hd (ZMod d) x))]
  exact avg_unit_val hd f

omit [NeZero d] in
lemma ShortLaw.uniform (w : ShortLaw n M L T 𝒟) (f : ZMod M → ℝ) :
    w.avg (fun x _ _ => f x) = (∑ x, f x)/(M:ℝ) := by
  simp only [ShortLaw.avg,← sum_mul,w.prob,one_mul]

theorem ShortLaw.reduce (w : ShortLaw n M L T 𝒟) (hd : d ∣ M) (f : ZMod d → ZMod d → ℝ) :
    w.avg (fun x _ _ => f (ZMod.castHom hd (ZMod d) x)
      (ZMod.castHom hd (ZMod d) ((n:ZMod M)-x))) =
      (∑ x : ZMod d, f x ((n:ZMod d)-x))/(d:ℝ) := by
  simp only [map_sub,map_natCast]
  rw [w.uniform]
  exact avg_residue hd (fun x => f x ((n:ZMod d)-x))

theorem ShortLaw.reduce_left (w : ShortLaw n M L T 𝒟) (hl : 0 < L) (hd : d ∣ M) (hc : 𝒟 d)
    (f : ZMod d → ZMod d → ℝ) :
    w.avg (fun x a _ => primeMark L a * f (ZMod.castHom hd (ZMod d) x)
      (ZMod.castHom hd (ZMod d) ((n:ZMod M)-x))) =
      (∑ u : (ZMod d)ˣ, f u ((n:ZMod d)-u))/(d.totient:ℝ) := by
  simp only [map_sub,map_natCast]
  rw [ShortLaw.avg,← w.left.weight hl hd hc (fun x => f x ((n:ZMod d)-x))]
  refine congrArg (· / (M:ℝ)) (sum_congr rfl fun x _ => ?_)
  rw [← w.row]
  simp only [← sum_mul,Fintype.sum_bool,primeMark,ite_true,Bool.false_eq_true,ite_false,
    zero_mul,mul_zero,add_zero]

theorem ShortLaw.reduce_right (w : ShortLaw n M L T 𝒟) (ht : 0 < T) (hd : d ∣ M) (hc : 𝒟 d)
    (f : ZMod d → ZMod d → ℝ) :
    w.avg (fun x _ b => primeMark T b * f (ZMod.castHom hd (ZMod d) x)
      (ZMod.castHom hd (ZMod d) ((n:ZMod M)-x))) =
      (∑ u : (ZMod d)ˣ, f ((n:ZMod d)-u) u)/(d.totient:ℝ) := by
  have he := w.right.weight ht hd hc (fun y => f ((n:ZMod d)-y) y)
  rw [← (Equiv.subLeft (n:ZMod M)).sum_comp] at he
  simp only [Equiv.subLeft_apply,map_sub,map_natCast,sub_sub_cancel] at he ⊢
  rw [ShortLaw.avg,← he]
  refine congrArg (· / (M:ℝ)) (sum_congr rfl fun x _ => ?_)
  rw [sum_comm,← w.column]
  simp only [← sum_mul,Fintype.sum_bool,primeMark,ite_true,Bool.false_eq_true,ite_false,
    zero_mul,mul_zero,add_zero]

#print axioms Tracks.weight
#print axioms ShortLaw.uniform
#print axioms ShortLaw.reduce
#print axioms ShortLaw.reduce_left
#print axioms ShortLaw.reduce_right

end ZwsAudit.PrimeMark
end
