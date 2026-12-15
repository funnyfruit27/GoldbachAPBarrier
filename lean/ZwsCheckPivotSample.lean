import ZwsCheckPivotKernel

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Pivot
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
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

def poly (f : ℕ → ℝ) (Q x : ℕ) := ∑ d ∈ Icc 1 Q, if d ∣ x then f d else 0

def corner (c : Bool) (h x : ℕ) := if c then 2*h-x else x
def centerAt (c : Bool) (h : ℕ) := if c then 2*h else 0

lemma in_corner (hx : x ∈ stem h) (c : Bool) (m : ℕ) :
    m ∣ corner c h x ↔ x ≡ centerAt c h [MOD m] := by
  cases c
  · exact Nat.modEq_zero_iff_dvd.symm
  exact (Nat.modEq_iff_dvd' (show x ≤ 2*h by have := (mem_Ioc.mp hx).2; omega)).symm

def onImage (f : ℕ → ℝ) (Q h : ℕ) (c : Bool) (u : ℕ) :=
  ∑ x ∈ stem h, if foot h x = u then poly f Q (corner c h x) ^ 2 else 0

lemma onImage_nn (f : ℕ → ℝ) (Q h : ℕ) (c : Bool) (u : ℕ) :
    0 ≤ onImage f Q h c u := by
  refine sum_nonneg fun x _ => ?_
  split <;> positivity

lemma onImage_eq (f : ℕ → ℝ) (Q : ℕ) (c : Bool) (hx : x ∈ stem h) :
    onImage f Q h c (foot h x) = poly f Q (corner c h x) ^ 2 := by
  rw [onImage,sum_eq_single_of_mem x hx,ite_eq_left rfl]
  exact fun y hy hne => ite_eq_right (fun hh => hne (foot_inj h hy hx hh))

def quadraticSieve (f : ℕ → ℝ) (Q h z : ℕ) (c : Bool) : BoundingSieve :=
  {goldbachSieve h z with
    support := (stem h).image (foot h)
    weights := onImage f Q h c
    weights_nonneg := onImage_nn f Q h c
    totalMass := h * gcdForm f Q}

theorem same_height (f : ℕ → ℝ) (Q h z : ℕ) (c : Bool) :
    selbergG (quadraticSieve f Q h z c) z = selbergG (goldbachSieve h z) z := rfl

#print axioms in_corner
#print axioms onImage_eq
#print axioms same_height

end ZwsAudit.Pivot
end
