import ZwsCheckGateSplit

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Gate
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Slice ZwsAudit.Zero ZwsAudit.Balance
open PrimeSimplex MeasureTheory
open scoped Topology
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma small_count (hn : 2 ≤ n) :
    ((thin n).card:ℝ) ≤ (n:ℝ) / (⌊(n:ℝ)^(1/6:ℝ)⌋₊:ℕ) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hu : 1 ≤ ⌊(n:ℝ)^(1/6:ℝ)⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 1/6))
  have hc : ⌊(n:ℝ)^(1/6:ℝ)⌋₊ ≤ n :=
    Nat.floor_le_of_le (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1:ℝ)/6 ≤ 1))
  refine Grid.square_count hu hc ?_ ?_
  · intro m hm
    obtain ⟨h1,h2,_⟩ := pool_info (mem_filter.mp hm).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro m hm
    obtain ⟨h,h'⟩ := mem_filter.mp hm
    refine ⟨h',fun p hp => (Nat.cast_lt (α:=ℝ)).mp ?_⟩
    exact (Nat.floor_le (by positivity : (0:ℝ) ≤ (n:ℝ)^(1/6:ℝ))).trans_lt (factor_floor h hp).2

theorem thin_bound : ∀ᶠ n : ℕ in atTop, Even n →
    amount n (thin n) ≤ 1/1000 * bench n := by
  filter_upwards [eventually_ge_atTop 72,
    Hinge.slow 18000 2 (by norm_num : (0:ℝ) < 1/6)] with n hn ht ev
  let u := ⌊(n:ℝ)^(1/6:ℝ)⌋₊
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hu : (1:ℝ) ≤ u := by
    exact_mod_cast (show 1 ≤ u from Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 1/6)))
  have hx : 9000 * log n^2 ≤ u := by
    have hy : (n:ℝ)^(1/6:ℝ) < u+1 := Nat.lt_floor_add_one _
    linarith
  refine (amount_upper n _).trans ((mul_le_mul_of_nonneg_right (small_count (by omega : 2 ≤ n))
    (sq_nonneg _)).trans ?_)
  change (n:ℝ)/u * log n^2 ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < (u:ℝ))]
  linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right (Hinge.size_budget hn ev) (Nat.cast_nonneg u)]

def genuine (n : ℕ) := (saved n).filter Nat.Prime

theorem genuine_in_hits : genuine n ⊆ hits n := by
  intro m hm
  obtain ⟨hs,hp⟩ := mem_filter.mp hm
  obtain ⟨_,h2,h3,h4,hq,_⟩ := pool_info (mem_filter.mp hs).1
  have hk : m.Coprime (m+(n-m)) := by
    rw [Nat.coprime_comm,Nat.coprime_self_add_left]
    exact ((Nat.coprime_primes hp hq).mpr (by omega)).symm
  rw [Nat.add_sub_of_le (by omega : m ≤ n)] at hk
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨SpectralChen.mem_center.mpr
    ⟨by omega,by omega,by omega,hk⟩,h3,h4⟩,hp,hq⟩

lemma genuine_bound (hn : 72 ≤ n) (ev : Even n) (hl : 10 ≤ log n)
    (hc : centralMass n ≤ threshold n) :
    amount n (genuine n) ≤ 1/1000 * bench n := by
  have hk : (1:ℝ) ≤ ZwsAudit.k n := by exact_mod_cast (show 1 ≤ ZwsAudit.k n from le_max_left _ _)
  have hi := central_hits (by omega : 1 < n) hl hc
  have he : ((genuine n).card:ℝ) ≤ (hits n).card := by
    exact_mod_cast card_le_card (genuine_in_hits (n:=n))
  refine (amount_upper n _).trans ((mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans ?_)
  linarith only [Hinge.bench_pos hn ev,hi,Hinge.sigma_budget hn ev,
    mul_le_mul_of_nonneg_left hk (show 0 ≤ ((hits n).card:ℝ) * log n^2 by positivity)]

#print axioms small_count
#print axioms thin_bound
#print axioms genuine_in_hits
#print axioms genuine_bound

end ZwsAudit.Gate
end
