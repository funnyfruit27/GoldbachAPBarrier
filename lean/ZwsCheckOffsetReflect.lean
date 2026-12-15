import ZwsCheckOffsetUniform
import ZwsCheckAnchorMain

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Offset
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology
open ZwsAudit.Anchor
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def originalSide (n r : ℕ) := sifted n (candidates n r) (teeth n)
def allRows (n r : ℕ) := (originalSide n r).image (fun p => n-p)
def extra (n r : ℕ) := allRows n r \ fiber n r

def signed (n : ℕ) (U : Finset ℕ) := log n * ∑ m ∈ U, (theta (n-m) - sigma n)
def shortfall (n r : ℕ) := -signed n (extra n r)

lemma reflected :
    p ∈ originalSide n r ↔ n/2 < p ∧ p ≤ 5*n/8 ∧ r ∣ n-p ∧ survives (teeth n) (n-p) := by
  simp only [originalSide,sifted,candidates,marked,mem_filter,mem_Ioc,and_assoc]

lemma member :
    m ∈ allRows n r ↔ 3*n ≤ 8*m ∧ 2*m < n ∧ r ∣ m ∧ survives (teeth n) m := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨h1,h2,hd,hs⟩ := reflected.mp hp
    exact ⟨by omega,by omega,hd,hs⟩
  · rintro ⟨h1,h2,hd,hs⟩
    have he := Nat.sub_sub_self (by omega : m ≤ n)
    exact mem_image.mpr ⟨n-m,reflected.mpr ⟨by omega,by omega,by rwa [he],by rwa [he]⟩,he⟩

lemma prime_sub (n r : ℕ) :
    (originalSide n r).filter Nat.Prime = sifted n (pulses n r) (teeth n) := by
  ext p
  simp only [originalSide,sifted,candidates,marked,pulses,samples,mem_filter]
  tauto

theorem raw_eq (n r : ℕ) : raw n r = signed n (allRows n r) := by
  have hb (p) (hp : p ∈ originalSide n r) : p ≤ n := by
    have := (reflected.mp hp).2.1
    omega
  have hi : Set.InjOn (fun p => n-p) ↑(originalSide n r) := by
    intro p hp q hq h
    have hp' := hb p hp
    have hq' := hb q hq
    change n-p = n-q at h
    omega
  rw [raw,signed,allRows,sum_image hi,sum_sub_distrib,countPr,sift,← prime_sub,sum_filter,
    countAll,sift]
  change _ * ((∑ p ∈ originalSide n r, (if p.Prime then logWeight p else 0)) -
    sigma n * ∑ _p ∈ originalSide n r, (1:ℝ)) = _
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm (sigma n)]
  congr 2
  exact sum_congr rfl fun p hp => by rw [Nat.sub_sub_self (hb p hp)];rfl

theorem fiber_sub (hn : 2 ≤ n) (ev : Even n) (r : ℕ) :
    fiber n r ⊆ allRows n r := by
  intro m h
  obtain ⟨hp,he⟩ := mem_filter.mp h
  obtain ⟨hl,hu,_,hf,_⟩ := (Gate.mem_panel ev).mp hp
  have hd : r ∣ m := he ▸ Nat.minFac_dvd m
  refine member.mpr ⟨hl.le,hu,hd,?_⟩
  intro q hq hq'
  obtain ⟨h1,h2⟩ := teeth_spec.mp hq
  have hc := hf q ((Nat.mem_primeFactorsList (by omega : m ≠ 0)).mpr ⟨h2,hq'⟩)
  exact (rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n) : (1:ℝ)<n)
    (show exponent < 1/6 by norm_num [exponent])).not_ge (hc.trans h1)

theorem split (hn : 2 ≤ n) (ev : Even n) (r : ℕ) :
    raw n r = Anchor.bias n r - shortfall n r := by
  rw [raw_eq,shortfall,extra,signed,signed,Anchor.bias,← sum_sdiff (fiber_sub hn ev r),mul_add]
  ring

#print axioms member
#print axioms raw_eq
#print axioms fiber_sub
#print axioms split

end ZwsAudit.Offset
end
