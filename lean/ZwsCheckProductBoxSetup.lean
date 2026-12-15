import ZwsCheckAbelMain
import ZwsCheckSupply
import ZwsCheckSecond

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.ProductBox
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

def sizeAt (y : ℕ) := y^64

def sliceAt (y k : ℕ) :=
  (Nat.primesLE (y^(k+1))).filter (fun r => y^k < r)

lemma in_slice {p : ℕ} :
    p ∈ sliceAt y k ↔ p.Prime ∧ y^k < p ∧ p ≤ y^(k+1) := by
  simp only [sliceAt,mem_filter,Nat.mem_primesLE]
  tauto

def partAt (y r s : ℕ) :=
  (sizeAt y:ℝ) / (r*s:ℕ)

def pool (y : ℕ) := (sliceAt y 9).biUnion fun r =>
  (sliceAt y 11).biUnion fun s => (ZwsAudit.box (partAt y r s)).image fun t => r*s*t

def eligible (y r s t : ℕ) : Prop :=
  r ∈ sliceAt y 9 ∧ s ∈ sliceAt y 11 ∧ t ∈ ZwsAudit.box (partAt y r s)

lemma in_pool :
    p ∈ pool y ↔ ∃ r s t, eligible y r s t ∧ r*s*t=p := by
  simp only [pool,mem_biUnion,mem_image,eligible]
  aesop

lemma supply_ready :
    ∀ᶠ y : ℕ in atTop, 10 ≤ y ∧ 4*Abel.toll ≤ log y ∧
      ∀ x : ℝ, (y:ℝ) ≤ x → x ≤ (ZwsAudit.box x).card * log x := by
  obtain ⟨B,hb⟩ := eventually_atTop.mp ZwsAudit.supply
  filter_upwards [eventually_ge_atTop 10,logNatTop.eventually (eventually_ge_atTop (4*Abel.toll)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop B)] with y hy ht hB
  refine ⟨hy,ht,fun x hx => ?_⟩
  have hp : 0 ≤ x := (Nat.cast_nonneg y).trans hx
  exact (show x ≤ 19/10*x by linarith).trans (hb x (le_trans hB hx))

#print axioms in_pool
#print axioms supply_ready

end ZwsAudit.ProductBox
end
