import ZwsCheckZeroSlope

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def line (n a b u r d : ℕ) (w : ℕ → ℝ) :=
  ∑ s ∈ zone n a b u r, w s * bit n (n-r*s) d

theorem line_primes (hw : Window n a b) (hr : 1 ≤ r) (hc : r.Coprime n)
    (hq : ∀ s, r*s ≡ n [MOD d] ↔ s ≡ q [MOD d]) (u : ℕ) :
    line n a b u r d theta = ∑ s ∈ (seqSet (lower n b u r) (upperIndex n a r) q d).filter
      (fun s => s.Coprime n), Real.log s := by
  rw [line,seqSet,sum_filter,sum_filter]
  refine sum_congr rfl fun s hs => ?_
  have h1 := ((in_zone hw hr).mp hs).2.1
  simp only [theta,bit,on_support h1 hc]
  have hf := (Nat.modEq_iff_dvd' h1).symm.trans (hq s)
  simp only [hf]
  by_cases hs : s.Prime <;> by_cases h : s.Coprime n <;> by_cases hq' : s ≡ q [MOD d] <;>
    simp [hs,h,hq']

theorem log_loss (hn : 1 ≤ n) (i j q d : ℕ) :
    |(∑ s ∈ (seqSet i j q d).filter (fun s => s.Coprime n), Real.log s) -
       ∑ s ∈ seqSet i j q d, Real.log s| ≤ Real.log n := by
  let S := seqSet i j q d
  have h : S.filter (fun s => ¬s.Coprime n) ⊆ n.primeFactors := by
    intro s hs
    obtain ⟨h1,h2⟩ := mem_filter.mp hs
    have hp := (mem_filter.mp h1).2.1
    have hd := of_not_not (mt hp.coprime_iff_not_dvd.mpr h2)
    exact Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
  have hh := sum_filter_add_sum_filter_not S (fun s => s.Coprime n) (fun s => Real.log s)
  have ht := log_dvd hn h
  have hg : 0 ≤ ∑ s ∈ S.filter (fun s => ¬s.Coprime n), Real.log s :=
    sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  unfold S at *
  rw [abs_le]
  constructor <;> linarith only [hh,ht,hg]

theorem seq_prime_est (hw : Window n a b) (hr : 1 ≤ r) (hc : r.Coprime n)
    (hd : 1 ≤ d) (hm : d ≤ u) (hgood : d.Coprime (n*r)) (h : GoodTheta K)
    (hK : 0 ≤ K) (hu : 2 ≤ u) (hl : 1 ≤ Real.log (n/r:ℕ)) :
    |line n a b u r d theta - width n a b u r / d.totient| ≤
      Real.log n + 2*K * apErr (n/r) := by
  have hn : 1 ≤ n := by have := hw.large; omega
  obtain ⟨h1,h2⟩ := Nat.coprime_mul_iff_right.mp hgood
  obtain ⟨q,hq,hx⟩ := solve h1 h2
  by_cases hz : (zone n a b u r).Nonempty
  · obtain ⟨s,hs⟩ := hz
    have ht := mem_Ioc.mp hs
    have hh : upperIndex n a r ≤ n/r :=
      Nat.div_le_div_right ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
    have hj : 2 ≤ lower n b u r := hu.trans (le_max_left _ _)
    rw [line_primes hw hr hc hx u,width,zone]
    exact (abs_sub_le _ _ _).trans (add_le_add (log_loss hn _ _ _ _)
      (seq_bound h hl hj (ht.1.le.trans ht.2) hh hd (hm.trans ((zone_limit hs).1.le.trans
        (zone_limit hs).2)) hq))
  have he := not_nonempty_iff_eq_empty.mp hz
  rw [line,width,he,sum_empty,card_empty,Nat.cast_zero,zero_div,sub_zero,abs_zero]
  unfold apErr
  have := Real.log_natCast_nonneg n
  positivity

#print axioms line_primes
#print axioms log_loss
#print axioms seq_prime_est

end ZwsAudit.Zero
end
