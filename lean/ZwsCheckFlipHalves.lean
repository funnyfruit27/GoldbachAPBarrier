import ZwsCheckFlipFactors

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

open ZwsAudit.Hinge

def two (n a b : ℕ) (t x : ℝ) :=
  (Hinge.balanced n a b t x).filter fun p => (rest (n-p)).Prime

def higher (n a b : ℕ) (t x : ℝ) :=
  (Hinge.balanced n a b t x).filter fun p => ¬(rest (n-p)).Prime

theorem higher_range (hw : Window n a b) (ht : 0 < t) (hp : p ∈ higher n a b t x) :
    p ∈ samples a b ∧ Squarefree (n-p) ∧ 3 ≤ (n-p).primeFactors.card ∧
    ArithmeticFunction.cardFactors (n-p) ≤ ⌊1/t⌋₊ ∧
    ∀ q ∈ (n-p).primeFactors, (n:ℝ)^t < q ∧ (q:ℝ) < (n:ℝ)^(1-x) := by
  obtain ⟨hb,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hs,hm,hc,hq⟩ := balanced_range hb hw ht
  exact ⟨ha,hs,many_primes (inside hw ha).1 hs hm hr,hc,hq⟩

theorem two_control (hw : Upper n a b) (hxy : band x y)
    (he : ε ≤ 1-2*y) (h4 : Real.log 4 ≤ ε * Real.log n)
    (hp : p ∈ two n a b t x) :
    rest (n-p) ∈ factorsAt n (x-ε) (1/2) ∧
    p ∈ twinSet n a b (rest (n-p)) 0 ∧
    mark n (spline x y) (n-p) ≤ (y-x)*(x+y) := by
  obtain ⟨hb,hr⟩ := mem_filter.mp hp
  obtain ⟨hc,hs⟩ := mem_filter.mp hb
  obtain ⟨ha,_,_,_⟩ := rough_mem.mp hc
  have hm := (inside hw.1 ha).1
  have hpn := (inside hw.1 ha).2.2.2
  have hl : 0 < Real.log n := by linarith only [hw.1.high]
  have hn : (0:ℝ)<n := by exact_mod_cast (by omega : 0 < n)
  have hsp := top_prime hm
  have h0 := rest_mul hm
  have h1 := product_size hw h4 ha hr.pos hsp.pos h0.symm
  have h2 := Real.log_le_log (by exact_mod_cast hr.pos : (0:ℝ) < rest (n-p))
    (Nat.cast_le.mpr (smaller hm hr))
  have h3 : y ≤ coordinate n (topFactor (n-p)) := by
    rw [coordinate,le_div_iff₀ hl]
    linarith only [h1,h2,mul_le_mul_of_nonneg_right he hl.le]
  have h5 : (n:ℝ)^(x-ε) < rest (n-p) := by
    have h6 := (div_lt_iff₀ hl).mp (lt_of_not_ge hs)
    rw [← Real.log_lt_log_iff (by positivity) (by exact_mod_cast hr.pos),Real.log_rpow hn]
    linarith only [h1,h6]
  have hd : rest (n-p) ∣ n-p := ⟨_,h0.symm⟩
  have h7 := (complement_good (sample_good hw.1 ha) hpn).of_dvd_left hd
  have h8 := omit_large hxy hl hr.pos hsp h3
  rw [h0] at h8
  exact ⟨in_factors.mpr ⟨hr,h5,semiprime_bound hm hr (Nat.sub_le _ _),h7.symm⟩,
    mem_filter.mpr ⟨ha,_,hsp,hsp.pos,h0.symm⟩,h8.trans_le (short_mark hxy hl hr)⟩

#print axioms higher_range
#print axioms two_control

end ZwsAudit.Flip
end
