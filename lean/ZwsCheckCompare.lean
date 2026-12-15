import ZwsCheckSigned

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! The actual signed price can be much larger than the common floor.
Use the difference itself, and record every negative term that was lost. -/

def oddLoss (N : ℕ) := ∑ i ∈ middle N, (1-liouvilleSign i) * max (-rawReflectedTerm N i) 0
def priceBudget (N : ℕ) := H N / (312500 * (k N : ℝ))

theorem exact_gap (n : 1024 ≤ N) :
    rawNet N - switched N + oddLoss N = 2 * both N := by
  unfold rawNet switched oddLoss both
  rw [←sum_sub_distrib,mul_sum,middle,sum_filter,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : 3*N ≤ 8*i ∧ 8*i ≤ 5*N
  · have z : i ∈ middle N := mem_filter.mpr ⟨hi,h⟩
    rw [ite_eq_left h,ite_eq_left h,flipSign,ite_eq_left z,←parity_single n hi]
    have g : gain N i = rawReflectedTerm N i + max (-rawReflectedTerm N i) 0 := by
      change max (rawReflectedTerm N i) 0 = _
      rcases le_total (rawReflectedTerm N i) 0 with e₁|e₁
      · rw [max_eq_right e₁,max_eq_left (neg_nonneg.mpr e₁),add_neg_cancel]
      · rw [max_eq_left e₁,max_eq_right (neg_nonpos.mpr e₁),add_zero]
    rw [g]
    ring
  · have a : i ∉ middle N := fun j => h (mem_filter.mp j).2
    rw [ite_eq_right h,ite_eq_right h,flipSign,ite_eq_right a,one_mul,sub_self,add_zero]

theorem actual_reduction (n : 1024 ≤ N) (g : 10 ≤ Real.log N)
    (u : priceBudget N < rawNet N - switched N) :
    threshold N < centralMass N := by
  exact lt_of_not_ge fun t₁ => u.not_ge ((parity_raw n).trans (thin_pair_price n g t₁))

theorem original_of_bidirectional_bound
    (u : ∀ᶠ N : ℕ in atTop, Even N → LocalGRH N → priceBudget N < 2*both N) :
    Original := by
  obtain ⟨d,h⟩ := eventually_atTop.mp u
  obtain ⟨d₁,l⟩ := eventually_atTop.mp
    (Sampling.log_nat_top.eventually (eventually_ge_atTop 10))
  refine ⟨twin_converges,positive_mass,max 1024 (max d₁ d),?_⟩
  intro N _ hn ev _ g m
  obtain ⟨x,y⟩ := max_le_iff.mp hn
  obtain ⟨y,z⟩ := max_le_iff.mp y
  exact False.elim ((h N z ev g).not_ge (thin_pair_price x (l N y) m))

theorem original_of_actual_gap
    (u : ∀ᶠ N : ℕ in atTop, Even N → LocalGRH N → priceBudget N < rawNet N - switched N) :
    Original := by
  apply original_of_bidirectional_bound
  filter_upwards [u,eventually_ge_atTop 1024] with N h n
  exact fun he hg => (h he hg).trans_le (parity_raw n)

#print axioms exact_gap
#print axioms actual_reduction
#print axioms original_of_bidirectional_bound
#print axioms original_of_actual_gap

end ZwsAudit
end
