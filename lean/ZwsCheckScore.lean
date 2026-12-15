import ZwsCheckWaves

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! The signed summand of the actual net, including both costs and the signed defect. -/

def score (w : WaveData) (m y : ℕ) :=
  (3/20) * (w.F m * primeWeight y) -
  (w.G m + w.G₂ m) * w.U y ^ 2 - w.defect m y - (3/10) * w.highCost m y

theorem score_sum (w : WaveData) (N : ℕ) (H : ℝ) :
    w.net N H = pairMean N H (score w) := by
  unfold WaveData.net WaveData.crossPrime WaveData.shortMoment WaveData.defectMoment
    WaveData.longMoment pairMean score
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,sub_div,mul_div_assoc]

theorem score_pair (w : WaveData) (hm : 1 < m) (u : Partner m)
    {y : ℕ} (v : Partner y) (hy : 1 < y) :
    score w m y = c * (w.F m * primeWeight y) := by
  have a₁ := (partner_iff_length hm).mp u
  have a₂ := (partner_iff_length hy).mp v
  have f : w.h m = 0 := by
    simp [WaveData.h,WaveData.ratio,show ¬ 3 ≤ m.primeFactorsList.length by omega,response]
  simp [score,WaveData.G,WaveData.G₂,WaveData.defect,WaveData.highCost,f,
    show ¬ 4 ≤ y.primeFactorsList.length by omega,c]

theorem valued (hn : 1024 ≤ N) (hm : m ∈ center N) (u : Partner m) (hp : (N-m).Prime) :
    score (reflectedWaves N) m (N-m) = c * (reflectedWaves N).F m := by
  rw [score_pair _ (center_gt_one (by omega) hm) u (.inl hp) hp.one_lt]
  simp [primeWeight,hp]

theorem two_scores (hn : 1024 ≤ N) (hm : m ∈ center N) (u : Partner m)
    (hp : (N-m).Prime) (f : Hidden N m) :
    score (reflectedWaves N) m (N-m) = c * b ∧
      score (reflectedWaves N) (N-m) m = c * b * primeWeight m := by
  rw [valued hn hm u hp, flat_F f,score_pair _ hp.one_lt (.inl hp) u
    (center_gt_one (by omega) hm),flat_F (hidden_prime hn (reflect_center hm) hp),mul_assoc]
  exact ⟨rfl,rfl⟩

theorem prime_semiprime (hn : 1024 ≤ N) (hp : p.Prime) (hq : q.Prime)
    (hx : N^2 ≤ p^5) (hy : N^2 ≤ q^5) (hm : p*q ∈ center N) (v : (N-p*q).Prime) :
    score (reflectedWaves N) (p*q) (N-p*q) = c*b ∧
    score (reflectedWaves N) (N-p*q) (p*q) = 0 := by
  have z := two_scores hn hm (.inr ⟨p,q,hp,hq,rfl⟩) v
    (hidden_product hp hq (big_len (by omega) hp hx) (big_len (by omega) hq hy))
  have z₂ : ¬ (p*q).Prime := by
    intro h
    have u := prime_iff_length.mp h
    have t := semiprime_iff_length.mp (show ∃ s r : ℕ, s.Prime ∧ r.Prime ∧ p*q = s*r
      from ⟨p,q,hp,hq,rfl⟩)
    omega
  simpa [primeWeight,z₂] using z

theorem true_pair (hn : 1024 ≤ N) (hm : m ∈ center N) (u : m.Prime) (v : (N-m).Prime) :
    score (reflectedWaves N) m (N-m) = c*b ∧
    score (reflectedWaves N) (N-m) m = c*b := by
  simpa [primeWeight,u] using two_scores hn hm (.inl u) v (hidden_prime hn hm u)

theorem nonpositive (hn : 1024 ≤ N) (hm : m ∈ center N)
    (u : ¬(Partner m ∧ (N-m).Prime)) :
    score (reflectedWaves N) m (N-m) ≤ 0 := by
  have w := reflected_bounds hn
  have h := w.pointwise_returns (by omega) hm
  have k : partnerWeight m * primeWeight (N-m) = 0 := by
    by_cases b₀ : Partner m
    · simp [primeWeight,show ¬(N-m).Prime from fun l => u ⟨b₀,l⟩]
    · simp [partnerWeight,b₀]
  rw [k,mul_zero] at h
  unfold score
  linarith only [h, w.small_layer_nonneg (i:=2) (by decide) m (reflect_center hm),
      w.small_layer_nonneg (i:=3) (by decide) m (reflect_center hm),(reflectedWaves N).high_nonneg m (N-m),
      w.left_nonneg hm]

#print axioms score_sum
#print axioms prime_semiprime
#print axioms true_pair
#print axioms nonpositive

end ZwsAudit
end
