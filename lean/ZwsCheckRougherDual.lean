import ZwsCheckRougherDiff

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def errorAt (n a b : ℕ) := exactPairs n a b - opportunity n a b

theorem dual (g : Global) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ z, useful n (2*j+29) z → ∀ U, tiny z U →
      ∀ f, Colors f → ∀ a b, Piece n a b →
      |errorAt n a b - mixedValue n a b (standard n) (modulus U) f| ≤ 2 * allowance n j := by
  filter_upwards [set_up g (by norm_num : (0:ℝ)<1/8),heavy_cost,loss_pay j,eventually_ge_atTop 4096,
    logNatTop.eventually (eventually_gt_atTop 1)] with n hr hh hp hn hl ev z hz U hu f hf a b hw
  obtain ⟨α,hα,hs⟩ := hz.choose hn hl
  obtain ⟨C,T,h,hb⟩ := hr ev _ (standard_scale hn).ok
  have h1 := (((hf.rules (modulus U) h.startQ).compare h hw).trans (hb a b)).trans (hp a b hw)
  have h2 := hf.cheaper h hw hs (modulus U) (hh z α hα U hu _)
  rw [abs_sub_comm] at h2
  rw [predicted,← sub_sub] at h1
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

def groupValue (n a b Q M d : ℕ) :=
  ∑ p ∈ (arena n a b).filter (fun p => (n-p).gcd M = d), baseValue n Q p

def others (n a b Q M : ℕ) :=
  ∑ d ∈ M.divisors.erase 1, |groupValue n a b Q M d|

def variation (n a b Q M : ℕ) :=
  |errorAt n a b - groupValue n a b Q M 1| + others n a b Q M

theorem grouped (n a b Q : ℕ) (hM : 1 ≤ M) (f : ℕ → ℝ) :
    mixedValue n a b Q M f =
      ∑ d ∈ M.divisors, groupValue n a b Q M d * f d := by
  simp only [groupValue,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have hh : (n-p).gcd M ∈ M.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,by omega⟩
  rw [sum_ite_eq _ _ _,ite_eq_left hh]

theorem first_group (n a b Q M : ℕ) :
    groupValue n a b Q M 1 = roughCorrelation n a b Q M := by
  simp only [groupValue,roughCorrelation,baseValue,Nat.Coprime]

#print axioms dual
#print axioms grouped
#print axioms first_group

end ZwsAudit.Rougher
end
