import ZwsCheckMarkedSharp

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def jointCell (n a b Q M K : ℕ) (r s : ℕ) :=
  ∑ p ∈ (arena n a b).filter (fun p => p.gcd M = r ∧ (n-p).gcd K = s), baseValue n Q p

def catalog (M K : ℕ) := M.divisors ×ˢ K.divisors

def nonemptyCost (n a b Q M K : ℕ) :=
  ∑ t ∈ (catalog M K).erase (1,1), |jointCell n a b Q M K t.1 t.2|

def common (n a b Q M K : ℕ) := opportunity n a b + jointCell n a b Q M K 1 1

def jointVariation (n a b Q M K : ℕ) :=
   |exactPairs n a b - common n a b Q M K| + nonemptyCost n a b Q M K

lemma in_catalog (hM : 1 ≤ M) (hK : 1 ≤ K) :
    (1,1) ∈ catalog M K :=
  mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩,
    Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩

lemma group_joint (n a b Q : ℕ) (hM : 1 ≤ M) (hK : 1 ≤ K) (f : ℕ → ℕ → ℝ) :
    valued n a b Q M K f =
      ∑ t ∈ catalog M K, jointCell n a b Q M K t.1 t.2 * f t.1 t.2 := by
  simp only [jointCell,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have hh : (p.gcd M,(n-p).gcd K) ∈ catalog M K := mem_product.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,by omega⟩,
     Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,by omega⟩⟩
  rw [sum_eq_single_of_mem _ hh]
  · simp
  intro z _ hne
  have ht : ¬(p.gcd M = z.1 ∧ (n-p).gcd K = z.2) :=
    fun h => hne (Prod.ext h.1.symm h.2.symm)
  simp [ht]

def jointSigns (v : ℕ → ℕ → ℝ) (c : ℝ) (r s : ℕ) :=
  if r = 1 ∧ s = 1 then 1 else if 0 ≤ v r s then c else -c

lemma signs_valid (v : ℕ → ℕ → ℝ) (hc : |C| ≤ 1) : admissible (jointSigns v C) := by
  refine ⟨by simp [jointSigns], fun e d => ?_⟩
  unfold jointSigns
  split_ifs <;> simp [hc]

lemma read_signs (n a b Q : ℕ) (hM : 1 ≤ M) (hK : 1 ≤ K) (c : ℝ) :
    valued n a b Q M K (jointSigns (jointCell n a b Q M K) c) =
      jointCell n a b Q M K 1 1 + c * nonemptyCost n a b Q M K := by
  rw [group_joint n a b Q hM hK,← add_sum_erase _ _ (in_catalog hM hK),nonemptyCost,mul_sum]
  congr 1
  · simp [jointSigns]
  refine sum_congr rfl fun z hz => ?_
  have ht : ¬ (z.1 = 1 ∧ z.2 = 1) := fun h => (mem_erase.mp hz).1 (Prod.ext h.1 h.2)
  rw [jointSigns,ite_eq_right ht]
  split
  · rename_i he
    rw [abs_of_nonneg he,mul_comm]
  rename_i he
  rw [abs_of_neg (lt_of_not_ge he)]
  ring

#print axioms group_joint
#print axioms signs_valid
#print axioms read_signs

end ZwsAudit.Marked
end
