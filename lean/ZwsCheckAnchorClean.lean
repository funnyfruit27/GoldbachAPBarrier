import ZwsCheckCapLoss

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Anchor
open ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}
variable {E : Finset ℕ}

/-- Samples whose complement is a multiple of r and avoids the first Z primes. -/
def Clean (n a b r Z : ℕ) (E : Finset ℕ) :=
  E ⊆ samples a b ∧ ∀ p ∈ E, r ∣ n-p ∧ ∀ q : ℕ, q.Prime → q ≤ Z → ¬ q ∣ n-p

theorem cover (h : Admits n a b r Z W K) (hs : ∀ q ∈ W, q ≤ Z) (he : Clean n a b r Z E) :
    (∑ p ∈ E, logWeight p) * height n r Z W ^ 2 ≤ raw n a b r (major n r Z W) := by
  rw [sum_mul,Cap.raw]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he.1 (fun p hp _ =>
    mul_nonneg (mul_nonneg (log_weight_nn h.hw hp) (flag_bounds _ _).1) (major_pos _ _ _ _ _)))
  apply le_of_eq
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hd,hq⟩ := he.2 p hp
  have hb : survives W (n-p) := fun q hq' => hq q (h.hp q hq') (hs q hq')
  rw [exact_height hb (fun q hp' hz _ => hq q hp' hz),flag,ite_eq_left hd,mul_one]

theorem clean_bound (h : Admits n a b r Z W K) (hs : ∀ q ∈ W, q ≤ Z) (he : Clean n a b r Z E) :
    (∑ p ∈ E, logWeight p) ≤ main n a b r W / height n r Z W + errors n Z W K := by
  have h1 : 1 ≤ height n r Z W := pool_pos _ h.size
  have h2 := one_le_pow₀ h1 (n:=2)
  have h3 : 0 ≤ errors n Z W K := by have := h.cost;unfold errors expense;positivity
  have ht := (cover h hs he).trans (major_upper h)
  have h4 : 0 < height n r Z W := zero_lt_one.trans_le h1
  rw [← mul_le_mul_iff_left₀ (pow_pos h4 2),add_mul]
  refine ht.trans (add_le_add ?_ (le_mul_of_one_le_right h3 h2))
  exact le_of_eq (by field_simp)

theorem clean_uniform (g : Global) (ht : 0 < t) (hy : 0 < y) (hx : x+2*y < 1) (he : 0 < ε) :
    ∃ (U : Finset ℕ) (K : ℝ), 0 < K ∧ ∀ᶠ n : ℕ in atTop, Even n →
      ∀ {a b : ℕ}, Window n a b → ∀ r ∈ factorsAt n t x,
        ∀ E : Finset ℕ, Clean n a b r (level n y) E →
        (∑ p ∈ E, logWeight p) ≤ budget n a b ε y / r + remCost n U y K := by
  obtain ⟨K,hK,h⟩ := rows g
  obtain ⟨U,hu,hc⟩ := select_primes he
  refine ⟨U,K,hK,?_⟩
  filter_upwards [admit_rows ht hy hx hu hK.le h,scale_at_large he ht x] with n hn hs ev a b hw r hr E hE
  obtain ⟨hA,hq⟩ := hn ev hw r hr
  obtain ⟨hp,_,_,hd⟩ := in_factors.mp hr
  have ht' := product_pre hu (by have := hw.large;omega : 0 < n) ev hc hd hA.pre
  refine (clean_bound hA hq hE).trans (add_le_add
    ((scaled_cap hA hd rfl hy hp ht').trans (main_budget hw ev hy he (hs r hr))) ?_)
  rw [remCost,errors,errors,expense,expense]
  have h0 := hA.cost
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (card_le_card (pre_subset U n))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) h0) (sq_nonneg _)

#print axioms clean_bound
#print axioms clean_uniform

end ZwsAudit.Anchor
end
