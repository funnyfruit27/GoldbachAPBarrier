import ZwsCheckProductBoxMany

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

lemma sf_part (hy : 10 ≤ y) (he : eligible y r s t) : Squarefree (r*s*t) := by
  obtain ⟨_,h1,h2,_⟩ := part_steps hy he
  have hr := (in_slice.mp he.1).1
  have hs := (in_slice.mp he.2.1).1
  have ht := t_prime he
  exact Nat.squarefree_mul_iff.mpr
    ⟨Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_primes hr ht).mpr (h1.trans h2).ne,
      (Nat.coprime_primes hs ht).mpr h2.ne⟩,
      Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hr hs).mpr h1.ne,hr.squarefree,hs.squarefree⟩,
      ht.squarefree⟩

lemma pool_shape (hy : 10 ≤ y) (hp : p ∈ pool y) :
    0 < p ∧ ¬p.Prime ∧ Squarefree p ∧ num p ≤ 3 ∧ beyond y p := by
  obtain ⟨r,s,t,he,rfl⟩ := in_pool.mp hp
  obtain ⟨h0,_,_,_⟩ := part_steps hy he
  have hr := (in_slice.mp he.1).1
  have hs := (in_slice.mp he.2.1).1
  have ht := t_prime he
  have hl : 0 < r*s := Nat.mul_pos hr.pos hs.pos
  have h : 0 < r*s*t := Nat.mul_pos hl ht.pos
  refine ⟨h,?_,sf_part hy he,?_,fun _ hq hd => h0.trans_le (smallest_right hq hd hy he)⟩
  · intro hap
    have hh := (Nat.dvd_prime hap).mp (dvd_mul_left t (r*s)) |>.resolve_left ht.ne_one
    have heq : 1 = r*s := Nat.eq_of_mul_eq_mul_right ht.pos (by rw [one_mul];exact hh)
    have h1 := Nat.le_mul_of_pos_right r hs.pos
    omega
  have hsub : (r*s*t).primeFactors ⊆ {r,s,t} := by
    intro p hp
    obtain ⟨hx,hv,_⟩ := Nat.mem_primeFactors.mp hp
    simp only [mem_insert,mem_singleton]
    rcases hx.dvd_mul.mp hv with h1|h1
    · rcases hx.dvd_mul.mp h1 with h2|h2
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hx hr).mp h2)
      exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hx hs).mp h2))
    exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hx ht).mp h1))
  refine (card_le_card hsub).trans ?_
  have h2 := card_insert_le r ({s,t} : Finset ℕ)
  have h3 := card_insert_le s ({t} : Finset ℕ)
  rw [card_singleton] at h3
  omega

#print axioms sf_part
#print axioms pool_shape

end ZwsAudit.ProductBox
end
