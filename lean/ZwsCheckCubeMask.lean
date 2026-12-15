import ZwsCheckCubeCut

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory SpectralChen
open ZwsAudit.Shell
open ZwsAudit.Screened hiding price
open ZwsAudit.Quarter (lights product bad Four light_primes product_dvd product_pos includes product_four four_cases coprime_here ticket)
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma collapse (hl : 0 < log n) (hm : 0 < m) (hh : α + 4*gap = β) :
    psi n α β m = ∑ d ∈ (product n m β).divisors, mob d * cut n α β d := by
  symm
  refine sum_subset (fun d hd => Nat.mem_divisors.mpr
    ⟨(Nat.mem_divisors.mp hd).1.trans (product_dvd n m β),hm.ne'⟩) ?_
  intro d hd hx
  by_cases he : β ≤ coordinate n d
  · rw [cut_low hh he,mul_zero]
  have hn : ¬Squarefree d := fun hs =>
    hx (Nat.mem_divisors.mpr ⟨includes hl hm (lt_of_not_ge he) hs (Nat.mem_divisors.mp hd).1,
      (product_pos n m β).ne'⟩)
  simp only [mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn,Int.cast_zero,zero_mul]

lemma psi_one (hl : 0 < log n) (hm : 0 < m) (ha : 0 ≤ α) (hh : α + 4*gap = β)
    (he : lights n m β = ∅) : psi n α β m = 1 := by
  have hx : product n m β = 1 := by simp [product,he,modulus]
  rw [collapse hl hm hh,hx]
  simp [cut_one n ha hh]

lemma confined (hl : 0 < log n) (hm : 0 < m) (ha : 0 ≤ α) (hh : α + 4*gap = β)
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
    rw [cut_high hh (h2.trans hc),mul_one]
  exact h.not_ge hh1.ge


#print axioms collapse
#print axioms psi_one
#print axioms confined

end ZwsAudit.Cube
end
