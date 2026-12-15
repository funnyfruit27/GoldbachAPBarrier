import ZwsCheckSweepSupport

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def goodIndex (z : ℕ) (v : ℕ × ℕ) :=
  Squarefree v.1 ∧ Squarefree v.2 ∧ beyond z v.1 ∧ beyond z v.2 ∧ 1 < v.1*v.2

structure Allowed (n i k : ℕ) (F : Finset (ℕ × ℕ)) : Prop where
  samples : F.card * cut n k ^ 4 ≤ standard n
  valid : ∀ v ∈ F, goodIndex (cut n i) v
  maxprod : ∀ v ∈ F, v.1*v.2 * cut n k ^ 4 ≤ standard n

def pick (n p : ℕ) (v : ℕ × ℕ) := v.1 ∣ p ∧ v.2 ∣ n-p

def flag (n p : ℕ) (v : ℕ × ℕ) := divides v.1 p * divides v.2 (n-p)

lemma flag_iff (n p : ℕ) (v : ℕ × ℕ) :
    flag n p v = if pick n p v then 1 else 0 := by
  by_cases h : v.1 ∣ p <;> by_cases h2 : v.2 ∣ n-p <;> simp [flag,pick,divides,h,h2]

lemma rough_subset (hp : 0 < p) (hd : d ∣ p) (hh : beyond z d) :
    d.primeFactors ∈ (openPrimes z p).powerset := by
  refine mem_powerset.mpr fun q hq => ?_
  obtain ⟨ha,hb,_⟩ := Nat.mem_primeFactors.mp hq
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ha,dvd_trans hb hd,hp.ne'⟩,hh _ ha hb⟩

variable {F : Finset (ℕ × ℕ)}

lemma flags_price (hg : ∀ v ∈ F, goodIndex z v) (hp : 0 < p) (ht : p < n) :
    ∑ v ∈ F, |flag n p v| ≤ duplex n p (spanCost z) := by
  have hs : F.filter (pick n p) ⊆
      ((openPrimes z p).powerset ×ˢ (openPrimes z (n-p)).powerset).image
        (fun w => (modulus w.1,modulus w.2)) := by
    intro v hv
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hv
    obtain ⟨ha,hb,hc,hd,_⟩ := hg v h1
    refine mem_image.mpr ⟨(v.1.primeFactors,v.2.primeFactors),mem_product.mpr
      ⟨rough_subset hp h2 hc,rough_subset (Nat.sub_pos_of_lt ht) h3 hd⟩,?_⟩
    exact Prod.ext (Nat.prod_primeFactors_of_squarefree ha) (Nat.prod_primeFactors_of_squarefree hb)
  have hh := (card_le_card hs).trans card_image_le
  rw [card_product,card_powerset,card_powerset] at hh
  simp only [flag_iff,apply_ite abs, abs_one,abs_zero,← sum_filter,sum_const,
    nsmul_eq_mul,mul_one,duplex,spanCost]
  exact_mod_cast hh

#print axioms flags_price

end ZwsAudit.Sweep
end
