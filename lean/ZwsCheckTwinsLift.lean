import ZwsCheckTwinsDuplex

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Twins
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
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A B : Basket}

def lossAt (n z : ℕ) (A : Basket) (p : ℕ) :=
  duplex n p (spanCost z) * |baseValue n (standard n) p| *
  |duplex n p (packet A) - duplex n p (survival z)|

lemma through (ha : valid A (Cap.primesTo z)) (y : ℕ) (n p s : ℕ) :
    duplex n p (packet (glued (retain (later z y) s) A)) =
      duplex n p (packet (retain (later z y) s)) * duplex n p (packet A) := by
  have hh := packet_glued (selected _ s) ha (separate z y) (later_prime z y) (prime_at z)
  rw [duplex,duplex,duplex,hh,hh,mul_mul_mul_comm]

lemma true_through (hy : z ≤ y) (n p : ℕ) :
    duplex n p (survival y) =
      duplex n p (witness (later z y)) * duplex n p (survival z) := by
  rw [duplex,duplex,duplex,cleaned hy,cleaned hy,mul_mul_mul_comm]

lemma pass_absent (hp : 0 < p) (ht : p < n) (h : ¬both n z p) :
    duplex n p (survival z) = 0 := by
  rw [duplex,survival,survival]
  by_cases hs : beyond z p
  · have hh : ¬beyond z (n-p) := fun hz => h ⟨hp,ht,hs,hz⟩
    simp [hh]
  simp [hs]

lemma pass_present (h : both n z p) : duplex n p (survival z) = 1 := by
  rw [duplex,survival,survival,ite_eq_left h.2.2.1,ite_eq_left h.2.2.2,one_mul]

lemma unchanged (hp : 0 < p) (ht : p < n) (hy : z ≤ y) (hs : ¬(both n z p ∧ s < peak n p)) :
    (duplex n p (packet (retain (later z y) s)) - duplex n p (witness (later z y))) *
      duplex n p (survival z) = 0 := by
  by_cases hg : both n z p
  · rw [retains hp ht hy (le_of_not_gt (fun h => hs ⟨hg,h⟩)),sub_self,zero_mul]
  rw [pass_absent hp ht hg,mul_zero]

#print axioms through
#print axioms true_through
#print axioms unchanged

end ZwsAudit.Twins
end
