import ZwsCheckPrimeMarkVeilProducts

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

lemma rawClean_full [NeZero M] {x : ZMod M} (hx : IsUnit x) (hc : U ⊆ M.primeFactors) :
    rawClean U x = 1 := by
  rw [rawClean,Sieve.mass_flag,ite_eq_left]
  exact fun p hp => (isUnit_survival x).mp hx p (hc hp)

lemma rawProduct_flip (n : ℕ) (α θ : ℝ) (m : ℕ) (x : ZMod (lawMod n α)) :
    rawProduct n α θ m true ((n:ZMod (lawMod n α))-x) = rawProduct n α θ m true x := by
  refine prod_congr rfl fun i _ => ?_
  rw [ringFace,sub_sub_cancel,vTable_flip]
  rfl

lemma rawProduct_left (h : BandData n α θ m) {x : ZMod (lawMod n α)} (hx : IsUnit x) :
    rawProduct n α θ m false x = 1 := by
  refine prod_eq_one fun i _ => ?_
  rw [ringFace,rawClean_full hx (h.sub i),vTable_left]

lemma rawProduct_right (h : BandData n α θ m) {x : ZMod (lawMod n α)} (hx : IsUnit x)
    (both : Bool) :
    rawProduct n α θ m both ((n:ZMod (lawMod n α))-x) =
      unitProduct n α θ m ((n:ZMod (lawMod n α))-x).val := by
  refine prod_congr rfl fun i hi => ?_
  rw [ringFace,sub_sub_cancel,rawClean_full hx (h.sub i),vTable_right (h.good i hi)]
  rfl

def coupledRaw (n : ℕ) (α θ : ℝ) (m : ℕ) (a b c : ℝ) (x : ZMod (lawMod n α)) :=
  1 - (1-a) * rawProduct n α θ m false x -
    (1-b) * rawProduct n α θ m false ((n:ZMod (lawMod n α))-x) -
    c * rawProduct n α θ m true x

variable {a₀ b₀ c₀ : ℝ}

lemma coupledRaw_swap (n : ℕ) (α θ : ℝ) (m : ℕ) (a b c : ℝ) (x : ZMod (lawMod n α)) :
    coupledRaw n α θ m a b c ((n:ZMod (lawMod n α))-x) =
      coupledRaw n α θ m b a c x := by
  rw [coupledRaw,coupledRaw,sub_sub_cancel,rawProduct_flip]
  ring

lemma coupledRaw_on_unit (h : BandData n α θ m) {x : ZMod (lawMod n α)} (hx : IsUnit x)
    (a b c : ℝ) :
    coupledRaw n α θ m a b c x =
      a - (1-b+c)*unitProduct n α θ m ((n:ZMod (lawMod n α))-x).val := by
  rw [coupledRaw,rawProduct_left h hx,← rawProduct_flip n α θ m x,rawProduct_right h hx,
    rawProduct_right h hx]
  ring

lemma coupledRaw_on_both (h : BandData n α θ m) {x : ZMod (lawMod n α)} (hx : IsUnit x)
    (hy : IsUnit ((n:ZMod (lawMod n α))-x)) (a b c : ℝ) :
    coupledRaw n α θ m a b c x = a + b - 1 - c := by
  have hi : rawProduct n α θ m true x = 1 := by
    rw [←rawProduct_flip n α θ m x,rawProduct_right h hx,←rawProduct_right h hx false,
      rawProduct_left h hy]
  rw [coupledRaw,rawProduct_left h hx,rawProduct_left h hy,hi]
  ring

#print axioms rawClean_full
#print axioms rawProduct_flip
#print axioms rawProduct_left
#print axioms rawProduct_right
#print axioms coupledRaw_swap
#print axioms coupledRaw_on_unit
#print axioms coupledRaw_on_both

end ZwsAudit.PrimeMark
end
