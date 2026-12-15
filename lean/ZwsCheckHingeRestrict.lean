import ZwsCheckHingeSmall

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Hinge
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

variable {S T : Finset ℕ} {f : ℝ → ℝ}

def total (n : ℕ) (S : Finset ℕ) (f : ℝ → ℝ) :=
  Real.log n * ∑ p ∈ S, logWeight p * mark n f (n-p)

def variation (n : ℕ) (S : Finset ℕ) (f : ℝ → ℝ) :=
  Real.log n * ∑ p ∈ S, |logWeight p * mark n f (n-p)|

theorem inside (hw : Window n a b) (hp : p ∈ samples a b) :
    2 ≤ n-p ∧ n-p < n ∧ 1 ≤ p ∧ p ≤ n := by
  have := mem_Ioc.mp (mem_filter.mp hp).1
  have := hw.upper
  have := hw.large
  omega

theorem abs_total (hl : 0 < Real.log n) (S : Finset ℕ) (f : ℝ → ℝ) :
    |total n S f| ≤ variation n S f := by
  rw [total,variation,abs_mul,abs_of_pos hl]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hl.le

theorem total_filter (n : ℕ) (S : Finset ℕ) (f : ℝ → ℝ) (P : ℕ → Prop) :
    total n S f = total n (S.filter P) f + total n (S.filter fun p => ¬P p) f := by
  unfold total
  rw [← mul_add,sum_filter_add_sum_filter_not]

theorem var_mono (hl : 0 < Real.log n) (hst : S ⊆ T) (f : ℝ → ℝ) :
    variation n S f ≤ variation n T f :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => abs_nonneg _)) hl.le

theorem shift_variation (hw : Window n a b) (hs : S ⊆ samples a b)
    (ht : ∀ p ∈ S, n-p ∈ T) (f : ℝ → ℝ) :
    variation n S f ≤ Real.log n * ∑ m ∈ T, Λ (n-m) * |mark n f m| := by
  refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hw.high] : 0 ≤ Real.log n)
  let J := S.image (fun p => n-p)
  have hJ : J ⊆ T := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    exact ht p hp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hJ
    (fun m _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg (mark n f m))))
  have hi : Set.InjOn (fun p => n-p) (S : Set ℕ) := by
    intro p hp q hq eq
    have := inside hw (hs hp)
    have := inside hw (hs hq)
    dsimp at eq
    omega
  unfold J
  rw [sum_image hi]
  apply le_of_eq
  refine sum_congr rfl (fun p hp => ?_)
  obtain ⟨_,_,hp1,hpn⟩ := inside hw (hs hp)
  rw [Nat.sub_sub_self hpn,ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp (hs hp)).2,
    abs_mul,logWeight,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp1))]

theorem small_excision (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (k : ℕ), 0 < t → t ≤ 1 →
      ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Window n a b →
      ∀ S ⊆ samples a b, (∀ p ∈ S, k ≤ (n-p).primeFactors.card ∧
      ((n-p).minFac:ℝ) ≤ (n:ℝ)^t) →
      variation n S (spline x y) ≤ C * Real.sqrt t * (10/11 : ℝ)^k * sigma n * n := by
  obtain ⟨C,hC,hm⟩ := smooth_small hx hxy hy
  refine ⟨C,hC,fun t k ht hu => ?_⟩
  filter_upwards [hm t k ht hu] with n hn he a b hw S hS hs
  refine le_trans (shift_variation hw hS ?_ _) (hn he)
  intro p hp
  obtain ⟨h1,h2,_⟩ := inside hw (hS hp)
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h1,h2⟩,hs p hp⟩

#print axioms small_excision

end ZwsAudit.Hinge
end
