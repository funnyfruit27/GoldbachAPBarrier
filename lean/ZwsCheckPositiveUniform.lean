import ZwsCheckPositiveNumbers
import ZwsCheckPositiveTransfer

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Positive
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def sieveWeight (n : ℕ) := survivesAt (pool n)
def raw (n a b : ℕ) := realSum n a b (long n) (sieveWeight n)
def deltaSum (n a b : ℕ) := sumForm n a b (long n) (sieveWeight n)

theorem encoded_loss (hu : ∀ F : ℕ → ℝ, (∀ d, |F d| ≤ 1) →
      |sumForm n a b (long n) (profile (depthCut n) F)| ≤ ε * n)
    {J : Finset (Finset ℕ)} (hJ : ∀ S ∈ J, S ⊆ pool n) (hd : ∀ S ∈ J, modulus S ≤ depthCut n) :
    |sumForm n a b (long n) (major J)| ≤ ε*n := by
  have hj : ∀ S ∈ J, ∀ q ∈ S, Nat.Prime q := fun S hS q hq =>
    (pool_spec n q (hJ S hS hq)).2
  have hf : profile (depthCut n) (encode J) = major J := funext (encode_alt hj hd)
  rw [← hf]
  exact hu (encode J) (encode_le hj)

theorem rough_bounds (g : Global) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Window n a b →
      raw n a b ≤ 2049 * (expected a b * sigma n) + ε*n ∧
      -(9/100000)*(expected a b * sigma n) - 3*(ε*n) ≤ deltaSum n a b := by
  filter_upwards [room,approx_profiles g he,uniform_rows g he,
    small_limit.eventually (eventually_gt_atTop 1),density_cap] with n ht ha hr hs hv
  intro ev a b hw
  have h := ht hw
  have hu : 1 ≤ long n := le_trans (by decide : 1 ≤ 2) h.cutoff
  have hd := (Nat.le_mul_of_pos_right (depthCut n) hu).trans h.fit
  have hp (q : ℕ) (hq : q ∈ pool n) : q ≤ long n ∧ Nat.Prime q :=
    ⟨(pool_spec n q hq).1.trans (sep h.scale.vpos).1,(pool_spec n q hq).2⟩
  obtain ⟨E,hE,hh,hx⟩ := hr hw
  obtain ⟨J,hJ,hJ',hc,hp',he'⟩ := estimates hw ev h.scale.vpos hs hd hE hh hx (hv ev)
  refine ⟨(sift_bound hw hu hp).trans hp',?_⟩
  have h1 := (abs_le.mp (encoded_loss (ha hw) hJ hJ')).1
  have h2 := transport hw hu ev hp hJ hc
  unfold deltaSum sieveWeight
  unfold picked counted at he'
  linarith only [h1,h2,he']

theorem rough_whole (g : Global) :
    ∀ᶠ n : ℕ in atTop, Even n →
      raw n (n/2) (5*n/8) ≤ 2050 * bench n ∧
      -(1/10000)*bench n ≤ deltaSum n (n/2) (5*n/8) := by
  filter_upwards [rough_bounds g (by norm_num : (0:ℝ) < 1/10000000),whole_window,
    eventually_ge_atTop 72] with n hh hw hn
  intro ev
  obtain ⟨h1,h2⟩ := hh ev (hw ev).1
  have hs := sigma_ge (by omega) ev
  have hx : (n:ℝ) ≤ 9 * bench n := by
    unfold bench
    linarith only [mid_width hn,mul_le_mul_of_nonneg_left hs (by
      have : (0:ℝ) ≤ n/9 := by positivity
      exact this.trans (mid_width hn))]
  unfold bench at *
  constructor <;> linarith only [hx,h1,h2,Nat.cast_nonneg (α:=ℝ) n]

#print axioms encoded_loss
#print axioms rough_bounds
#print axioms rough_whole

end ZwsAudit.Positive
end
