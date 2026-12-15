import ZwsCheckPrimeMarkTiltTrack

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

variable [NeZero M] {𝒟 : ℕ → Prop}

/-- The marginal on each tested modulus is the prescribed ideal one.
    Both arguments of first and second are expressed from their own end. -/
structure ShortLaw (n M : ℕ) [NeZero M] (L T : ℝ) (𝒟 : ℕ → Prop) where
  first : ZMod M → ℝ
  second : ZMod M → ℝ
  both : ZMod M → ℝ
  left : Tracks 𝒟 L first
  right : Tracks 𝒟 T second
  box : ∀ x, 0 ≤ both x ∧ both x ≤ first x ∧ both x ≤ second ((n:ZMod M)-x) ∧
    first x + second ((n:ZMod M)-x) ≤ 1 + both x

def ShortLaw.mass (w : ShortLaw n M L T 𝒟) (x : ZMod M) :=
  markCell (w.first x) (w.second ((n:ZMod M)-x)) (w.both x)

lemma ShortLaw.nn (w : ShortLaw n M L T 𝒟) (x : ZMod M) (i j : Bool) :
    0 ≤ w.mass x i j :=
  markCell_pos (w.box x).1 (w.box x).2.1 (w.box x).2.2.1 (w.box x).2.2.2 i j

lemma ShortLaw.prob (w : ShortLaw n M L T 𝒟) (x : ZMod M) :
    (∑ i : Bool, ∑ j : Bool, w.mass x i j) = 1 := by
  simp only [Fintype.sum_bool,ShortLaw.mass,markCell,ite_true,Bool.false_eq_true,ite_false]
  ring

lemma ShortLaw.row (w : ShortLaw n M L T 𝒟) (x : ZMod M) :
    (∑ j : Bool, w.mass x true j) = w.first x := by
  simp [ShortLaw.mass,markCell]

lemma ShortLaw.column (w : ShortLaw n M L T 𝒟) (x : ZMod M) :
    (∑ i : Bool, w.mass x i true) = w.second ((n:ZMod M)-x) := by
  simp [ShortLaw.mass,markCell]

def ShortLaw.avg (w : ShortLaw n M L T 𝒟) (f : ZMod M → Bool → Bool → ℝ) :=
  (∑ x, ∑ i : Bool, ∑ j : Bool, w.mass x i j * f x i j)/(M:ℝ)

def ShortLaw.jointMass (w : ShortLaw n M L T 𝒟) :=
  w.avg (fun _ a b => primeMark L a * primeMark T b)

lemma ShortLaw.joint (w : ShortLaw n M L T 𝒟) :
    w.jointMass = (∑ x : ZMod M, w.both x * (L*T))/(M:ℝ) := by
  simp [ShortLaw.jointMass,ShortLaw.avg,ShortLaw.mass,primeMark,markCell]

def MarkLaw.short (w : MarkLaw n M L T) (𝒟 : ℕ → Prop) : ShortLaw n M L T 𝒟 where
  first := markChance L
  second := markChance T
  both x := w.mass x true true
  left := track_plain ..
  right := track_plain ..
  box := w.box

lemma MarkLaw.short_joint (w : MarkLaw n M L T) (𝒟 : ℕ → Prop) :
    (w.short 𝒟).jointMass = w.jointMass := by
  rw [ShortLaw.joint,MarkLaw.joint_expand]
  rfl

#print axioms ShortLaw.nn
#print axioms ShortLaw.prob
#print axioms ShortLaw.row
#print axioms ShortLaw.column
#print axioms ShortLaw.joint
#print axioms MarkLaw.short_joint

end ZwsAudit.PrimeMark
end
