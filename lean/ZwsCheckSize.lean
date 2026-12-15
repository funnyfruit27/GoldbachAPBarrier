import ZwsCheckPrecision

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! Absolute size control from three moments of the actual reflected
sieve. No upper estimate on the number of semiprimes is needed. -/

def xy (N i : ℕ) := c * ((reflectedWaves N).F i * primeWeight (N-i))
def envelope (N i : ℕ) :=
  4*(reflectedWaves N).AU i (N-i) + (reflectedWaves N).BU i (N-i)

theorem prime_u (n : 1024 ≤ N) (h : m ∈ center N) (p₀ : (N-m).Prime) :
    (reflectedWaves N).U (N-m) ^ 2 = c := by
  have q := flat_profile (hidden_prime n (reflect_center h) p₀)
  have u : (reflectedWaves N).U (N-m) = c / Real.sqrt c :=
    congrArg (fun z => z.2.2.1) q
  rw [u,div_pow,Real.sq_sqrt c_pos.le]
  field_simp [c_pos.ne']

theorem dominate (n : 1024 ≤ N) (h : m ∈ center N) :
    8 * gain N m ≤ envelope N m + 4 * xy N m := by
  have a₀ : 0 ≤ envelope N m := by unfold envelope WaveData.AU WaveData.BU; positivity
  have v : 4 * |xy N m| ≤ envelope N m := by
    by_cases e₁ : (N-m).Prime
    · unfold envelope WaveData.AU WaveData.BU xy WaveData.F primeWeight
      rw [ite_eq_left e₁,mul_one,prime_u n h e₁]
      let w := reflectedWaves N
      have v := mul_nonneg c_pos.le (sq_nonneg (2*w.A m - w.B m))
      have u := mul_nonneg c_pos.le (sq_nonneg (2*w.A m + w.B m))
      rw [←abs_of_pos (show (0:ℝ)<4 by norm_num),←abs_mul,abs_le,abs_of_pos (show (0:ℝ)<4 by norm_num)]
      dsimp [w] at v u
      constructor <;> linarith only [v,u]
    · simpa [xy,primeWeight,e₁] using a₀
  have b₀ : 0 ≤ envelope N m + 4 * xy N m := by
    linarith only [v,neg_le_abs (xy N m)]
  by_cases u : Partner m ∧ (N-m).Prime
  · have r : gain N m = max (xy N m) 0 := by
      rw [gain,valued n h u.1 u.2,xy,primeWeight,ite_eq_left u.2,mul_one]
    rw [r]
    rcases le_total (xy N m) 0 with e₁|e₁
    · rw [max_eq_right e₁,mul_zero]
      exact b₀
    · rw [max_eq_left e₁]
      linarith only [v,le_abs_self (xy N m)]
  rw [gain_zero n h u,mul_zero]
  exact b₀

def priceCeiling (N : ℕ) :=
  4 * SpectralChen.total WaveData.AU N + SpectralChen.total WaveData.BU N +
    4 * (c * (reflectedWaves N).crossPrime N (H N))

theorem bound_price (n : 1024 ≤ N) :
    8 * total N / H N ≤ priceCeiling N := by
  have z := H_pos (show 1 < N by omega)
  have a₀ := sum_le_sum (fun i (hi : i ∈ center N) => dominate n hi)
  unfold total priceCeiling SpectralChen.total WaveData.crossPrime pairMean
  unfold envelope xy at a₀
  simp only [sum_add_distrib,←mul_sum] at a₀
  simp only [←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right a₀ z.le

theorem absolute_ceiling :
    ∀ᶠ N : ℕ in evenInfinity, total N < (43/40)*H N ∧
      negativeMass N < (537/500)*H N := by
  have u : Tendsto priceCeiling evenInfinity (𝓝 (4*1 + b/a + 4*(c*1))) :=
    ((compact_moments.totalAU.const_mul 4).add compact_moments.totalBU).add
      ((compact_moments.prime.const_mul c).const_mul 4)
  have v : 4*1 + b/a + 4*(c*1) < 43/5 := by norm_num [a,b,c,gap]
  filter_upwards [u.eventually (eventually_lt_nhds v),eventually_even_ge 1024,
    raw_floor] with N f n w
  have h := H_pos (show 1<N by omega)
  have z := (div_lt_iff₀ h).mp ((bound_price n).trans_lt f)
  have a₁ : negativeMass N ≤ ∑ m ∈ center N, localLoss N m :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_right ..)
  rw [loss_sum] at a₁
  unfold floorScore at w
  constructor <;> linarith only [z,a₁,w,h]

#print axioms dominate
#print axioms bound_price
#print axioms absolute_ceiling

end ZwsAudit.Nine
end
