import ZwsCheckCapSquare

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

def twinSet (n a b r Z : ℕ) := (samples a b).filter (fun p =>
    ∃ s : ℕ, s.Prime ∧ Z < s ∧ n-p = r*s)

def row (n a b r Z : ℕ) := ∑ p ∈ twinSet n a b r Z, logWeight p

theorem twin_rough (hp : p ∈ twinSet n a b r Z) (q : ℕ)
    (hq : q.Prime) (hz : q ≤ Z) (hr : ¬q ∣ r) : ¬q ∣ n-p := by
  obtain ⟨s,hs,hu,he⟩ := (mem_filter.mp hp).2
  rw [he,hq.dvd_mul]
  intro h
  have hd := h.resolve_left hr
  have hh := (Nat.coprime_primes hq hs).mpr (hz.trans_lt hu).ne
  exact hq.coprime_iff_not_dvd.mp hh hd

theorem log_weight_nn (hw : Window n a b) (hp : p ∈ samples a b) : 0 ≤ logWeight p :=
  Real.log_nonneg (by exact_mod_cast (Hinge.inside hw hp).2.2.1)

theorem major_lower (h : Admits n a b r Z W K) (hs : ∀ q ∈ W, q ≤ Z) :
    row n a b r Z * height n r Z W ^ 2 ≤ raw n a b r (major n r Z W) := by
  rw [row,sum_mul,raw]
  have he : twinSet n a b r Z ⊆ samples a b := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he (fun p hp _ =>
    mul_nonneg (mul_nonneg (log_weight_nn h.hw hp) (flag_bounds _ _).1) (major_pos _ _ _ _ _)))
  apply le_of_eq
  refine sum_congr rfl fun p hp => ?_
  have hb : survives W (n-p) := fun q hq => twin_rough hp q (h.hp q hq) (hs q hq) (h.pre q hq)
  obtain ⟨s,_,_,eq⟩ := (mem_filter.mp hp).2
  rw [exact_height hb (twin_rough hp),flag,ite_eq_left (show r ∣ n-p from ⟨s,eq⟩),mul_one]

theorem upper_sieve (h : Admits n a b r Z W K) (hs : ∀ q ∈ W, q ≤ Z) :
    row n a b r Z ≤ main n a b r W / height n r Z W + errors n Z W K := by
  have h1 : 1 ≤ height n r Z W := pool_pos _ h.size
  have h2 := one_le_pow₀ h1 (n:=2)
  have h3 : 0 ≤ errors n Z W K := by have := h.cost;unfold errors expense;positivity
  have ht := (major_lower h hs).trans (major_upper h)
  have h4 : 0 < height n r Z W := zero_lt_one.trans_le h1
  rw [← mul_le_mul_iff_left₀ (pow_pos h4 2),add_mul]
  refine ht.trans (add_le_add ?_ (le_mul_of_one_le_right h3 h2))
  exact le_of_eq (by field_simp)

#print axioms upper_sieve

end ZwsAudit.Cap
end
