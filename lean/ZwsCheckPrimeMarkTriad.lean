import ZwsCheckPrimeMarkDivisors

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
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
variable {a b c d e g k l m n p q r s i j u v w x y z t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

structure Triad (Q p r s t : ℕ) : Prop where
  pos : 0 < p
  sqfree : Squarefree p
  lt : r < s
  gt : s < t
  all : marked Q p = {r,s,t}
  small : t ≤ Q
  first : r.Prime
  second : s.Prime
  third : t.Prime
  divisor : r*s*t ∣ p

lemma triad_of (hp : 0 < p) (hf : Squarefree p) (he : (marked Q p).card = 3) :
    ∃ r s t : ℕ, Triad Q p r s t := by
  obtain ⟨r,s,t,h1,h2,hh⟩ := sorted_three he
  obtain ⟨hr,ha,_⟩ := (small_mem hp).mp (show r ∈ marked Q p by simp [hh])
  obtain ⟨hs,hb,_⟩ := (small_mem hp).mp (show s ∈ marked Q p by simp [hh])
  obtain ⟨ht,hc,hu⟩ := (small_mem hp).mp (show t ∈ marked Q p by simp [hh])
  have hst := (Nat.coprime_primes hs ht).mpr h2.ne
  have hrt := (Nat.coprime_primes hr ht).mpr (h1.trans h2).ne
  have hrs := (Nat.coprime_primes hr hs).mpr h1.ne
  exact ⟨r,s,t,hp,hf,h1,h2,hh,hu,hr,hs,ht,
    (Nat.coprime_mul_iff_left.mpr ⟨hrt,hst⟩).mul_dvd_of_dvd_of_dvd
      (hrs.mul_dvd_of_dvd_of_dvd ha hb) hc⟩

namespace Triad
variable (h : Triad Q p r s t)
include h

lemma divides (q : ℕ) (hq : q ∈ marked Q p) : q ∣ r*s*t := by
  rw [h.all,mem_insert,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl
  · exact dvd_trans (dvd_mul_right ..) (dvd_mul_right ..)
  · exact dvd_trans (dvd_mul_left ..) (dvd_mul_right ..)
  exact dvd_mul_left ..

lemma cofactor (hX : X ≤ Q) : beyond X (p/(r*s*t)) := by
  have he := Nat.mul_div_cancel' h.divisor
  have hs : (r*s*t).Coprime (p/(r*s*t)) := Nat.coprime_of_squarefree_mul
    (by rw [he];exact h.sqfree)
  intro v hv hd
  by_contra! hh
  have ha := h.divides v ((small_mem h.pos).mpr
    ⟨hv,dvd_trans hd (Nat.div_dvd_of_dvd h.divisor),hh.trans hX⟩)
  exact hv.not_dvd_one (hs.gcd_eq_one ▸ Nat.dvd_gcd ha hd)

lemma eight (f : ℕ → ℝ) (h0 : ∀ d ∈ p.divisors, f d ≠ 0 → d ≤ Q) :
    ∑ d ∈ p.divisors, f d = f 1 + f r + f s + f t + f (r*s) + f (r*t) +
      f (s*t) + f (r*s*t) := by
  have hst := (Nat.coprime_primes h.second h.third).mpr h.gt.ne
  have hrt := (Nat.coprime_primes h.first h.third).mpr (h.lt.trans h.gt).ne
  have hrs := (Nat.coprime_primes h.first h.second).mpr h.lt.ne
  rw [restrict_support h.pos h.sqfree h.divisor h.divides f h0,
    sum_coprime_divisors (Nat.coprime_mul_iff_left.mpr ⟨hrt,hst⟩),
    sum_coprime_divisors hrs,h.first.divisors,h.second.divisors,h.third.divisors]
  simp only [sum_pair h.first.one_lt.ne,sum_pair h.second.one_lt.ne,
    sum_pair h.third.one_lt.ne,one_mul,mul_one]
  ring

end Triad

#print axioms triad_of
#print axioms Triad.divides
#print axioms Triad.cofactor
#print axioms Triad.eight

end ZwsAudit.PrimeMark
end
