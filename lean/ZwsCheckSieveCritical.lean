import ZwsCheckSieveSparse
import ZwsCheckSieveGoal

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ} {P : Finset ℕ} {v u : ℝ}

theorem forced_general (H : SmallAP) (hu : 0 < u) (hv : 0 ≤ v)
    (huv : u+v < gain) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
    ∀ {a b : ℕ}, Upper n a b → LongEnough n a b v →
    ∀ m : ℕ, budget m ≤ 1/2 → ∀ P ⊆ head (radius n m u),
      |2 * ((compounds n a b P).card:ℝ) - model n a b P| ≤
        (2 * budget m + ε) * model n a b P := by
  have hv' : v < 1 := by unfold gain at huv; linarith
  have hu' : u ≤ 1 := by unfold gain at huv; linarith
  filter_upwards [balanced H hu hv huv (by linarith : 0 < ε/2),
    negligible_primes hv' (by linarith : 0 < ε/4)] with n h hthin
  intro he a b hw hl m hm P hP
  have hd : 1 < Real.log n := by linarith [hw.1.high]
  have hs : P ⊆ head (Real.log n) := hP.trans (Nat.primesLE_mono
    (Nat.floor_mono (radius_le hd.le m hu')))
  have ht := hthin he hw hl P hs
  have hz := h he hw.1 hl m hm P hP (-1) (by norm_num)
  have hv0 := split_count n a b P
  have hp := mul_pos hε (model_pos hw.1 hl he (P:=P) (fun _ h => (Nat.mem_primesLE.mp (hs h)).2))
  unfold oddSide at hv0
  rw [abs_le] at hz ⊢
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (primeSide n a b P).card]

theorem depth_pos (hl : 1 < Real.log n) : 1 < depth n := Real.one_lt_rpow hl (by norm_num)

theorem depth_le (hl : 1 ≤ Real.log n) : depth n ≤ Real.log n := by
  unfold depth
  conv_rhs => rw [← Real.rpow_one (Real.log n)]
  exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)

set_option maxRecDepth 8192 in
theorem forced (H : SmallAP) :
    ∀ᶠ n : ℕ in atTop, Even n →
    ∀ {a b : ℕ}, Upper n a b → LongEnough n a b (1/8192) →
    ∀ P ⊆ head (depth n), 0 < model n a b P ∧
      |2 * ((compounds n a b P).card:ℝ) - model n a b P| < model n a b P / 1000 := by
  filter_upwards [forced_general H (by norm_num : (0:ℝ)<13/20000)
    (by norm_num : (0:ℝ)≤1/8192) (by norm_num [gain])
    (by norm_num : (0:ℝ)<1/10000)] with n hn
  intro he a b hw hl P hp
  have h0 := model_pos hw.1 hl he (P:=P) (fun _ h => (Nat.mem_primesLE.mp (hp h)).2)
  have hr : radius n 31 (13/20000) = depth n := by norm_num [radius,depth]
  rw [← hr] at hp
  have ht := hn he hw hl 31 (budget31.trans (by norm_num)) P hp
  refine ⟨h0,ht.trans_lt ?_⟩
  have hb : 2 * budget 31 + 1/10000 < 1/1000 := by
    exact lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left budget31
      (by norm_num : (0:ℝ) ≤ 2)) _) (by norm_num)
  linarith only [mul_lt_mul_of_pos_right hb h0]

def route (n : ℕ) : Prop :=
  ∃ a b : ℕ, Upper n a b ∧ LongEnough n a b (1/8192) ∧
    ∃ P ⊆ head (depth n),
      ((compounds n a b P).card : ℝ) ≤ 999/2000 * model n a b P


theorem no_deficit (H : SmallAP) : ∀ᶠ n : ℕ in atTop, Even n → ¬ route n := by
  filter_upwards [forced H] with n hf
  intro he r
  obtain ⟨a,b,hw,hl,P,hP,ht⟩ := r
  linarith [(abs_lt.mp (hf he hw hl P hP).2).1]

theorem middle_supply (H : SmallAP) :
    ∀ᶠ n : ℕ in atTop, Even n →
    let P := head (depth n)
    let a := n/2
    let b := 5*n/8
    let z := model n a b P
    let S := compounds n a b P
    0 < z ∧ Balance n a b P (1/1000) ∧
    999/2000 * z < (S.card:ℝ) ∧ (S.card:ℝ) < 1001/2000 * z ∧
    ∀ p ∈ S, (a < p ∧ p ≤ b) ∧ p.Prime ∧ Odd (ArithmeticFunction.cardFactors (n-p)) ∧
      3 ≤ ArithmeticFunction.cardFactors (n-p) ∧
      depth n < ((n-p).minFac:ℝ) ∧ (n-p).minFac^3 ≤ n-p := by
  filter_upwards [forced H,fixed_power H,long_middle (by norm_num : (0:ℝ)<1/8192)]
    with n hf hbal hmid
  intro he P a b z S
  obtain ⟨hw,hl⟩ := hmid he
  have hU : Upper n a b := ⟨hw,by unfold b; omega⟩
  obtain ⟨hz,ht⟩ := hf he hU hl P (Subset.refl _)
  rw [abs_lt] at ht
  have hy := zero_lt_one.trans (depth_pos (by linarith [hw.high] : 1 < Real.log n))
  exact ⟨hz,hbal he hw hl _ (Subset.refl _),by unfold S z; linarith,
    by unfold S z; linarith,fun _ hp => compound_arithmetic hw hy.le hp⟩

#print axioms forced_general
#print axioms forced
#print axioms no_deficit
#print axioms middle_supply

end ZwsAudit.Sieve
end
