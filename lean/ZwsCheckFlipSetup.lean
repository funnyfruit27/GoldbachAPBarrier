import ZwsCheckFlipSquare
import ZwsCheckFlipRange

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Flip
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive ZwsAudit.Cap
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ} {α β c : ℝ}

theorem uniform (h : GoodTheta K) (hk : 0 ≤ K)
    (ht : 0 < t) (hx : x ≤ 1/2) (ha : 0 < α) (ha' : α < 1/4) (hu : primes U) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Window n a b →
      ∀ r ∈ factorsAt n t x,
        Can n a b (floorCut n α) r (Cap.level n α) (sieve U n) K ∧
        (∀ q ∈ sieve U n, q ≤ Cap.level n α) ∧ Cap.level n α ≤ a := by
  filter_upwards [prices,fits ha' (modulus U),powers_enough ht (modulus U),r_log hx t,
    (large_level ha).eventually (eventually_ge_atTop (modulus U)),
    (large_level (show 0 < α + 1/4 by positivity)).eventually (eventually_ge_atTop 2)]
    with n hpr h1 h2 hlog h3 h4 ev a b hw r hr
  obtain ⟨hp,h5,_,hc⟩ := in_factors.mp hr
  have h6 : modulus U < r := by exact_mod_cast (h2.trans_lt h5)
  have h7 := beyond_level hu h6 hp
  have hs := pre_subset U n
  have hz := (mod_pos hu).trans_le h3
  have hm := le_trans (Nat.mul_le_mul_right _ (modulus_mono hu hs)) h1
  have ht' : floorCut n α ≤ n :=
    (Nat.floor_le_of_le (Hinge.root_range hw (by linarith : α+1/4 ≤ 1/2))).trans
      (hw.sorted.trans hw.ab.2.2)
  exact ⟨⟨hw,ev,h,hpr,hk,hp.pos,hc.symm,hz,hu.mono hs,fun q hq => (h7 q (hs hq)).2,
    pre_safe hu (by have := hw.large;omega),h4,ht',hlog r hr,hm⟩,
    fun q hq => (h7 q (hs hq)).1.trans h3,Nat.floor_le_of_le
      (Hinge.root_range hw (by linarith : α ≤ 1/2))⟩

theorem main_nn (h : Can n a b u r Z W K) : 0 ≤ expectedAt n a b u r W :=
  mul_nonneg (by unfold width;positivity) (density_nonneg h.even h.hp)

theorem main_bound (h : Can n a b u r Z (sieve U n) K) (hu : primes U)
    (hc : closeProduct U ε) (hz : Z = Cap.level n α) (ha : 0 < α) :
    expectedAt n a b u r (sieve U n) / height n r Z (sieve U n) ≤
      width n a b u r * ((1+ε) * sigma n * Cap.scale r) / (α * Real.log n) := by
  let W := sieve U n
  have hn : (0:ℝ) < n := by exact_mod_cast (by have := h.hw.large;omega : 0 < n)
  have hl : 0 < Real.log n := by linarith only [h.hw.high]
  have hM : 1 ≤ n*r*modulus W :=
    Nat.mul_pos (Nat.mul_pos (by have := h.hw.large;omega) h.pr) (mod_pos h.hp)
  have hd := denominator hM (by positivity : 0 ≤ (n:ℝ)^α)
  rw [show ⌊(n:ℝ)^α⌋₊ = Z from hz.symm,Real.log_rpow hn] at hd
  have hD : α*Real.log n ≤ Cap.scale (n*r*modulus W) * height n r Z W := hd
  have hG : 0 < height n r Z W := zero_lt_one.trans_le (pool_pos _ h.size)
  have he := product_pre hu (by have := h.hw.large;omega : 0 < n) h.even hc h.cop.symm h.pre
  rw [div_le_div_iff₀ hG (by positivity)]
  refine (mul_le_mul_of_nonneg_left hD (main_nn h)).trans ?_
  have hw : 0 ≤ width n a b u r := by unfold width;positivity
  rw [expectedAt]
  dsimp [W]
  dsimp [W] at hG
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg hw hG.le)]

#print axioms uniform
#print axioms main_bound

end ZwsAudit.Flip
end
