import ZwsCheckQuarterTest

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quarter
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open ZwsAudit.Screened
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def lights (n m : ℕ) (β : ℝ) := m.primeFactors.filter (fun p => coordinate n p < β)
def heavy (n m : ℕ) := m.primeFactors.filter (fun p => 1/4 < coordinate n p)
def product (n m : ℕ) (β : ℝ) := modulus (lights n m β)
def bad (n m : ℕ) (α β : ℝ) : Prop :=
  2 ≤ (lights n m β).card ∧ α < coordinate n (product n m β)

lemma light_iff : p ∈ lights n m β ↔ p.Prime ∧ p ∣ m ∧ m ≠ 0 ∧ coordinate n p < β := by
  simp only [lights,mem_filter,Nat.mem_primeFactors,and_assoc]
lemma heavy_iff : p ∈ heavy n m ↔ p.Prime ∧ p ∣ m ∧ m ≠ 0 ∧ 1/4 < coordinate n p := by
  simp only [heavy,mem_filter,Nat.mem_primeFactors,and_assoc]
lemma light_primes (n m : ℕ) (β : ℝ) : ∀ p ∈ lights n m β, Nat.Prime p :=
  fun _ hp => (light_iff.mp hp).1
lemma product_pos (n m : ℕ) (β : ℝ) : 0 < product n m β := mod_pos (light_primes n m β)
lemma product_dvd (n m : ℕ) (β : ℝ) : product n m β ∣ m :=
  (mod_dvd (light_primes n m β)).mpr (fun _ hp => (light_iff.mp hp).2.1)
lemma factors_product (n m : ℕ) (β : ℝ) : (product n m β).primeFactors = lights n m β :=
  Nat.primeFactors_prod (light_primes n m β)
lemma log_product (n m : ℕ) (β : ℝ) :
    coordinate n (product n m β) = ∑ q ∈ lights n m β, coordinate n q :=
  Screened.log_prod n (light_primes n m β)

lemma includes (hl : 0 < log n) (hm : 0 < m) (hd : coordinate n d < β)
    (hs : Squarefree d) (he : d ∣ m) : d ∣ product n m β := by
  have hh : modulus d.primeFactors = d := Nat.prod_primeFactors_of_squarefree hs
  rw [← hh]
  refine (mod_dvd (fun p hp => (Nat.mem_primeFactors.mp hp).1)).mpr ?_
  intro p hp
  obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have h : p ∈ lights n m β := light_iff.mpr ⟨hp,hpd.trans he,hm.ne',
    lt_of_le_of_lt (coord_mono hl hp.pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hpd)) hd⟩
  rw [← factors_product] at h
  exact (Nat.mem_primeFactors.mp h).2.1

lemma collapse (hl : 0 < log n) (hm : 0 < m) (hh : α < β) :
    psi n α β m = ∑ d ∈ (product n m β).divisors, mob d * cut n α β d := by
  symm
  refine sum_subset (fun d hd => Nat.mem_divisors.mpr
    ⟨(Nat.mem_divisors.mp hd).1.trans (product_dvd n m β),hm.ne'⟩) ?_
  intro d hd hx
  by_cases he : β ≤ coordinate n d
  · rw [last hh he,mul_zero]
  have hn : ¬Squarefree d := fun hs =>
    hx (Nat.mem_divisors.mpr ⟨includes hl hm (lt_of_not_ge he) hs (Nat.mem_divisors.mp hd).1,
      (product_pos n m β).ne'⟩)
  simp only [mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn,Int.cast_zero,zero_mul]

lemma psi_one (hl : 0 < log n) (hm : 0 < m) (ha : 0 ≤ α) (hh : α < β)
    (he : lights n m β = ∅) : psi n α β m = 1 := by
  have hx : product n m β = 1 := by simp [product,he,modulus]
  rw [collapse hl hm hh,hx]
  simp [cut_one n ha hh]

lemma confined (hl : 0 < log n) (hm : 0 < m) (ha : 0 ≤ α) (hh : α < β)
    (h : psi n α β m < 0) : bad n m α β := by
  have he : (lights n m β).Nonempty := by
    by_contra! h0
    rw [psi_one hl hm ha hh h0] at h
    norm_num at h
  rw [collapse hl hm hh] at h
  constructor
  · by_contra! hc
    have h1 := card_pos.mpr he
    obtain ⟨p,hp⟩ := card_eq_one.mp (show (lights n m β).card = 1 by omega)
    have hq : p.Prime := light_primes n m β p (hp ▸ mem_singleton_self _)
    have hf : product n m β = p := by simp [product,hp,modulus]
    rw [hf,hq.divisors,sum_pair (Ne.symm hq.ne_one),Zero.mob1,Zero.mobp hq,cut_one n ha hh] at h
    linarith only [(cut_range n p hh).2,h]
  by_contra! hc
  obtain ⟨p,hp⟩ := he
  have hp1 := light_primes n m β p hp
  have hd : p ∣ product n m β := dvd_prod_of_mem (fun q => q) hp
  have h1 := hp1.one_lt.trans_le (Nat.le_of_dvd (product_pos n m β) hd)
  have hh1 : (∑ d ∈ (product n m β).divisors, mob d * cut n α β d) = 0 := by
    rw [← mobius_zero h1]
    refine sum_congr rfl fun d hd => ?_
    have h2 := coord_mono hl (Nat.pos_of_mem_divisors hd)
      (Nat.le_of_dvd (product_pos n m β) (Nat.mem_divisors.mp hd).1)
    rw [first hh (h2.trans hc),mul_one]
  exact h.not_ge hh1.ge

#print axioms product_dvd
#print axioms log_product
#print axioms collapse
#print axioms psi_one
#print axioms confined

end ZwsAudit.Quarter
end
