import ZwsCheckScreenedPrime

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Screened
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Gate ZwsAudit.Anchor ZwsAudit.Cap
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def composite (n : ℕ) := (pool n).filter (fun m => ¬m.Prime)
def portion (n r : ℕ) := (composite n).filter (fun m => m.minFac = r)
def locations (n r : ℕ) := (portion n r).image (fun m => n-m)
def income (n r : ℕ) := amount n (portion n r)

lemma at_least_two (hm : 1 < m) (hp : ¬m.Prime) : 2 ≤ m.primeFactorsList.length := by
  have h0 : m.primeFactorsList.length ≠ 0 := by
    intro he
    have h := Nat.prod_primeFactorsList (by omega : m ≠ 0)
    rw [List.length_eq_zero_iff.mp he,List.prod_nil] at h
    omega
  rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime,ArithmeticFunction.cardFactors_apply] at hp
  omega

lemma least_base (hm : m ∈ composite n) : m.minFac ∈ bases n := by
  obtain ⟨hm,hp⟩ := mem_filter.mp hm
  obtain ⟨h1,h2,_,_,h3,_⟩ := pool_info hm
  have hr := Nat.minFac_prime (by omega : m ≠ 1)
  have hpow := (least_power h1 (at_least_two h1 hp)).trans (show m ≤ n by omega)
  refine in_factors.mpr ⟨hr,(factor_floor hm (least_mem h1)).2,?_,coprime_anchor h1 h2 h3⟩
  simpa using upper_power (by decide : 0 < 2) hpow

lemma prime_branch (n : ℕ) : (pool n).filter Nat.Prime = Gate.genuine n := by
  ext m
  simp only [Gate.genuine,saved,mem_filter]
  refine ⟨fun ⟨h,hp⟩ => ⟨⟨h,hp.squarefree,?_⟩,hp⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [← ArithmeticFunction.cardFactors_eq_one_iff_prime,ArithmeticFunction.cardFactors_apply] at hp
  omega

theorem split_supply (n : ℕ) :
    amount n (pool n) = amount n (Gate.genuine n) + ∑ r ∈ bases n, income n r := by
  have h1 : amount n (pool n) = amount n (Gate.genuine n) + amount n (composite n) := by
    rw [← prime_branch,amount,amount,amount,← mul_add,composite,sum_filter_add_sum_filter_not]
  rw [h1]
  congr 1
  unfold income portion amount
  simp only [sum_filter]
  rw [← mul_sum,sum_comm]
  refine congrArg (fun t => log n * t) (sum_congr rfl fun m hm => ?_)
  simp only [sum_ite_eq,ite_eq_left (least_base hm)]

lemma place_info (hp : p ∈ locations n r) :
    p ∈ samples (n/2) (5*n/8) ∧ n-p ∈ portion n r := by
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
  obtain ⟨_,h2,h3,_,hp,_⟩ := pool_info (mem_filter.mp (mem_filter.mp hm).1).1
  rw [Nat.sub_sub_self (by omega : m ≤ n)]
  exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hp⟩,hm⟩

lemma income_sum (n r : ℕ) :
    income n r = log n * ∑ p ∈ locations n r, logWeight p := by
  have hi : Set.InjOn (fun m => n-m) ↑(portion n r) := by
    intro u hu v hv he
    have h (m) (hm : m ∈ portion n r) := (pool_info (mem_filter.mp (mem_filter.mp hm).1).1).2.1
    have hu' := h u hu
    have hv' := h v hv
    change n-u = n-v at he
    omega
  rw [locations,sum_image hi,income,amount]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  have hp := (pool_info (mem_filter.mp (mem_filter.mp hm).1).1).2.2.2.2.1
  rw [theta,ite_eq_left hp]
  rfl

#print axioms least_base
#print axioms prime_branch
#print axioms split_supply
#print axioms place_info
#print axioms income_sum

end ZwsAudit.Screened
end
