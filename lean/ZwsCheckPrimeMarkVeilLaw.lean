import ZwsCheckPrimeMarkVeilBound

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

/-- The *raw* law matches uniform residues only on the specified tests. The marks have
    no extra coin flips: they are exactly the two indicators of being units. -/
structure SiftLaw (n M : ℕ) [NeZero M] (L T : ℝ) (𝒟 : ℕ → Prop) where
  weight : ZMod M → ℝ
  bounds : ∀ x, weight x ∈ Set.Icc (0:ℝ) 2
  total : ∑ x, weight x = (M:ℝ)
  raw : ∀ (d : ℕ) [NeZero d] (hd : d ∣ M), 𝒟 d → ∀ f : ZMod d → ℝ,
    (∑ x, weight x * f (ZMod.castHom hd (ZMod d) x)) =
      ∑ x : ZMod M, f (ZMod.castHom hd (ZMod d) x)
  left : Tracks 𝒟 L (fun x => weight x * unitFlag x)
  right : Tracks 𝒟 T (fun y => weight ((n:ZMod M)-y) * unitFlag y)

variable [NeZero M] {𝒟 : ℕ → Prop}

def SiftLaw.avg (w : SiftLaw n M L T 𝒟) (f : ZMod M → ℝ) :=
  (∑ x : ZMod M, w.weight x * f x)/(M:ℝ)

def siftMark (L : ℝ) (x : ZMod M) := unitFlag x * L

def SiftLaw.jointMass (w : SiftLaw n M L T 𝒟) :=
  w.avg (fun x => siftMark L x * siftMark T ((n:ZMod M)-x))

lemma siftMark_square (L : ℝ) (x : ZMod M) :
    siftMark L x ^ 2 = L*siftMark L x := by
  rw [siftMark,unitFlag]
  split <;> ring

lemma SiftLaw.prob (w : SiftLaw n M L T 𝒟) : w.avg (fun _ => 1) = 1 := by
  have h0 := NeZero.pos M
  simp only [SiftLaw.avg,mul_one,w.total,div_self (show (M:ℝ) ≠ 0 by positivity)]

variable [NeZero d]

theorem SiftLaw.reduce (w : SiftLaw n M L T 𝒟) (hd : d ∣ M) (hc : 𝒟 d)
    (f : ZMod d → ZMod d → ℝ) :
    w.avg (fun x => f (ZMod.castHom hd (ZMod d) x)
      (ZMod.castHom hd (ZMod d) ((n:ZMod M)-x))) =
      (∑ x : ZMod d, f x ((n:ZMod d)-x))/(d:ℝ) := by
  simp only [SiftLaw.avg,map_sub,map_natCast]
  rw [w.raw d hd hc (fun x => f x ((n:ZMod d)-x))]
  exact avg_residue hd (fun x => f x ((n:ZMod d)-x))

theorem SiftLaw.reduce_left (w : SiftLaw n M L T 𝒟) (hl : 0 < L) (hd : d ∣ M) (hc : 𝒟 d)
    (f : ZMod d → ZMod d → ℝ) :
    w.avg (fun x => siftMark L x * f (ZMod.castHom hd (ZMod d) x)
      (ZMod.castHom hd (ZMod d) ((n:ZMod M)-x))) =
      (∑ u : (ZMod d)ˣ, f u ((n:ZMod d)-u))/(d.totient:ℝ) := by
  simp only [map_sub,map_natCast,SiftLaw.avg,siftMark,mul_assoc]
  simpa only [mul_assoc] using w.left.weight hl hd hc (fun x => f x ((n:ZMod d)-x))

theorem SiftLaw.reduce_right (w : SiftLaw n M L T 𝒟) (ht : 0 < T) (hd : d ∣ M) (hc : 𝒟 d)
    (f : ZMod d → ZMod d → ℝ) :
    w.avg (fun x => siftMark T ((n:ZMod M)-x) * f (ZMod.castHom hd (ZMod d) x)
      (ZMod.castHom hd (ZMod d) ((n:ZMod M)-x))) =
      (∑ u : (ZMod d)ˣ, f ((n:ZMod d)-u) u)/(d.totient:ℝ) := by
  have he := w.right.weight ht hd hc (fun y => f ((n:ZMod d)-y) y)
  rw [← (Equiv.subLeft (n:ZMod M)).sum_comp] at he
  simp only [Equiv.subLeft_apply,map_sub,map_natCast,sub_sub_cancel,mul_assoc] at he
  simpa only [SiftLaw.avg,siftMark,map_sub,map_natCast,mul_assoc] using he

#print axioms siftMark_square
#print axioms SiftLaw.prob
#print axioms SiftLaw.reduce
#print axioms SiftLaw.reduce_left
#print axioms SiftLaw.reduce_right

end ZwsAudit.PrimeMark
end
