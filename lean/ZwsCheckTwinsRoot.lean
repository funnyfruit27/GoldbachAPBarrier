import ZwsCheckMarkedMain
import Conjectures.EmberEdisonNumberTheory.LixiangSieveMethods.AnalyticNumberTheory.SieveMethods.SelbergSieve

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def foot (h p : ℕ) := p * (2*h-p)

def stem (h : ℕ) := Ioc 0 h
def path (h m c : ℕ) := (stem h).filter fun p => p ≡ c [MOD m]

def rootAt (h d p : ℕ) := p*p ≡ p*(2*h) [MOD d]

lemma root_iff (hp : p ≤ h) (d : ℕ) :
    rootAt h d p ↔ d ∣ foot h p := by
  rw [rootAt,Nat.modEq_iff_dvd' (Nat.mul_le_mul_left p (by omega : p ≤ 2*h)),
    foot,Nat.mul_sub]

lemma carry (hr : p ≡ r [MOD d]) (h : ℕ) :
    rootAt h d p ↔ rootAt h d r := by
  have h1 := hr.mul hr
  have h2 := hr.mul_right (2*h)
  unfold rootAt
  exact ⟨fun hh => h1.symm.trans (hh.trans h2), fun hh => h1.trans (hh.trans h2.symm)⟩

def testing (h d : ℕ) := (range d).filter (rootAt h d)

def segment (V : Finset ℕ) (d r : ℕ) := V.filter fun p => p ≡ r [MOD d]

lemma enters (hd : 1 ≤ d) (h p : ℕ) :
    ∑ r ∈ testing h d, (if p ≡ r [MOD d] then (1:ℝ) else 0) =
    if rootAt h d p then 1 else 0 := by
  have he : p ≡ p%d [MOD d] := (Nat.mod_modEq p d).symm
  by_cases hh : rootAt h d p
  · have ht : p%d ∈ testing h d := mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ hd),(carry he _).mp hh⟩
    rw [sum_eq_single_of_mem _ ht,ite_eq_left hh,ite_eq_left he]
    intro r hr hne
    refine ite_eq_right fun hu => hne ?_
    change p%d = r%d at hu
    rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1),eq_comm] at hu
  rw [ite_eq_right hh]
  exact sum_eq_zero fun r hr => ite_eq_right fun hx => hh ((carry hx h).mpr (mem_filter.mp hr).2)

theorem count_roots (hd : 1 ≤ d) (hV : V ⊆ stem h) :
    ((V.filter fun p => d ∣ foot h p).card:ℝ) =
    ∑ r ∈ testing h d, ((segment V d r).card:ℝ) := by
  simp only [segment,← sum_boole]
  rw [sum_comm (s:=testing h d)]
  refine sum_congr rfl fun p hp => ?_
  rw [enters hd,root_iff (mem_Ioc.mp (hV hp)).2]
  by_cases hv : d ∣ foot h p <;> simp [hv]

#print axioms root_iff
#print axioms carry
#print axioms count_roots

end ZwsAudit.Twins
end
