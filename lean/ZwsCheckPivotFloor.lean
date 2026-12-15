import ZwsCheckPivotBasic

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

def sumOver (f : ℕ → ℝ) (x : ℕ) := ∑ d ∈ x.divisors, f d
def harmonicSum (f : ℕ → ℝ) (x : ℕ) := ∑ d ∈ Icc 1 x, f d / (d:ℝ)

lemma floor_count (f : ℕ → ℝ) (x : ℕ) :
    ∑ y ∈ Icc 1 x, sumOver f y =
      ∑ d ∈ Icc 1 x, f d * ((x/d:ℕ):ℝ) := by
  have h1 (y : ℕ) (hy : y ∈ Icc 1 x) : y.divisors = (Icc 1 x).filter fun d => d ∣ y := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp hy
    ext d
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 ha,(Nat.le_of_dvd ha h.1).trans hb⟩,h.1⟩,
      fun h => ⟨h.2,by omega⟩⟩
  have h2 : ∑ y ∈ Icc 1 x, sumOver f y =
      ∑ y ∈ Icc 1 x, ∑ d ∈ Icc 1 x, if d ∣ y then f d else 0 :=
    sum_congr rfl fun y hy => by rw [sumOver,h1 y hy,sum_filter]
  rw [h2,sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [show ((Icc 1 x).filter fun y => d ∣ y).card = x/d from multiple_card (mem_Icc.mp hd).1 x]

#print axioms floor_count

end ZwsAudit.Pivot
end
