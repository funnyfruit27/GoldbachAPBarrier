import ZwsCheckGateMain
import ZwsCheckAnchorFactor
import ZwsCheckCapLoss

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Anchor
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Gate ZwsAudit.Zero ZwsAudit.Balance
open ZwsAudit.Cap
open scoped Topology

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def bases (n : ℕ) := factorsAt n (1/6) (1/2)

def fiber (n r : ℕ) := (panel n).filter fun m => m.minFac = r

def hits (n r : ℕ) := (fiber n r).filter fun m => (n-m).Prime

def mirrors (n r : ℕ) := (hits n r).image fun m => n-m

def bias (n r : ℕ) := log n * ∑ m ∈ fiber n r, (theta (n-m) - sigma n)

def gain (n r : ℕ) := max 0 (bias n r)

theorem base_of_mem (ev : Even n) (hm : m ∈ panel n)
    (hp : (n-m).Prime) : m.minFac ∈ bases n := by
  obtain ⟨hl,hu,_,hf,hc⟩ := (mem_panel ev).mp hm
  have h1 : 1 < m := by omega
  have hr := Nat.minFac_prime (by omega : m ≠ 1)
  have hco := coprime_anchor h1 hu hp
  have hpow := (least_power h1 (by omega : 2 ≤ m.primeFactorsList.length)).trans
    (show m ≤ n by omega)
  refine in_factors.mpr ⟨hr,strict_anchor hco hr (hf _ (least_mem h1)),?_,hco⟩
  simpa using upper_power (by decide : 0 < 2) hpow

theorem split_active (hn : 8 ≤ n) (ev : Even n) :
    drift n ≤ ∑ r ∈ bases n, bias n r := by
  unfold drift bias fiber
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg n)
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro m hm
  simp only [sum_ite_eq]
  split
  · exact le_rfl
  · rename_i h
    have hp : ¬ (n-m).Prime := fun hp => h (base_of_mem ev hm hp)
    rw [theta,ite_eq_right hp]
    exact sub_nonpos.mpr (zero_le_one.trans (sigma_ge (by omega) ev))

theorem total_gain (hn : 8 ≤ n) (ev : Even n) :
    drift n ≤ ∑ r ∈ bases n, gain n r :=
  (split_active hn ev).trans (sum_le_sum fun _ _ => le_max_right _ _)

theorem mirror_info (ev : Even n) (hp : p ∈ mirrors n r) :
    p ∈ samples (n/2) (5*n/8) ∧ n-p ∈ fiber n r := by
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hp
  obtain ⟨hm,hp⟩ := mem_filter.mp hm
  obtain ⟨hl,hu,_⟩ := (mem_panel ev).mp (mem_filter.mp hm).1
  rw [Nat.sub_sub_self (by omega : m ≤ n)]
  exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hp⟩,hm⟩

theorem mirror_sum (ev : Even n) (r : ℕ) :
    (∑ p ∈ mirrors n r, logWeight p) = ∑ m ∈ fiber n r, theta (n-m) := by
  have hi : Set.InjOn (fun m => n-m) ↑(hits n r) := by
    intro u hu v hv he
    have h (m) (hm : m ∈ hits n r) := ((mem_panel ev).mp
      (mem_filter.mp (mem_filter.mp hm).1).1).2.1
    have hu' := h u hu
    have hv' := h v hv
    change n-u = n-v at he
    omega
  rw [mirrors,sum_image hi,hits,sum_filter]
  rfl

theorem bias_eq (ev : Even n) (r : ℕ) :
    bias n r = log n * (∑ p ∈ mirrors n r, logWeight p) -
      log n * ((fiber n r).card:ℝ) * sigma n := by
  rw [mirror_sum ev,bias,sum_sub_distrib,mul_sub,sum_const,nsmul_eq_mul,mul_assoc]

theorem gain_le (hn : 2 ≤ n) (ev : Even n) (r : ℕ) :
    gain n r ≤ log n * (∑ p ∈ mirrors n r, logWeight p) := by
  have hl := Real.log_natCast_nonneg n
  have hs := zero_le_one.trans (sigma_ge hn ev)
  rw [gain,bias_eq ev]
  exact max_le (mul_nonneg hl (sum_nonneg (fun p _ => Real.log_natCast_nonneg p)))
    (sub_le_self _ (by positivity))

#print axioms base_of_mem
#print axioms split_active
#print axioms total_gain
#print axioms mirror_info
#print axioms mirror_sum
#print axioms bias_eq
#print axioms gain_le

end ZwsAudit.Anchor
end
