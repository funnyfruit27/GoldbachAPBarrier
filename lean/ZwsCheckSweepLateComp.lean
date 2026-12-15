import ZwsCheckSweepSides

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open scoped ArithmeticFunction.Moebius
open ZwsAudit.Tune
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

lemma compress (hi : 4 ≤ i) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b → ∀ j D c,
    |paired n i j a b (west c D) (east c D) - dot n i j a b D c| ≤
      ε * capacityAt n := by
  have hx := logNatTop.eventually (eventually_ge_atTop (room i * blendCost i / ε))
  filter_upwards [hx,logNatTop.eventually (eventually_gt_atTop 0),eventually_ge_atTop 2,
    cut_large i 0 4] with n hh hl hn hz ev a b hw j D c
  rw [pow_zero,mul_one] at hz
  have ha := kept_price (a:=a) (b:=b) (j:=j) hi hn ev (by exact_mod_cast hz)
  have hb : 0 ≤ blendCost i := by
    have := Real.log_pos (show (1:ℝ) < 4 by norm_num)
    unfold blendCost;positivity
  have hc := capacity_nonneg hn ev
  rw [div_le_iff₀ he] at hh
  refine (dot_error hw hl i j D c).trans ?_
  apply le_of_mul_le_mul_right _ hl
  linarith only [mul_le_mul_of_nonneg_right ha hb,mul_le_mul_of_nonneg_right hh hc]

def rangeAt (n k D : ℕ) := 1 ≤ D ∧ D * (cut n k)^4 ≤ standard n

lemma in_range (h : rangeAt n k D) (c : Bool) : fitsBox n k (west c D) (east c D) := by
  cases c <;> simpa [fitsBox,west,east,rangeAt] using h

def secondEstimate (n i j a b D : ℕ) (c : Bool) := opportunity n a b + dot n i j a b D c

theorem both_tests (g : Global) (k : ℕ) (he : 0 < ε) :
    ∃ t : ℕ, 20 ≤ t ∧ ∀ i : ℕ, t ≤ i → ∃ s : ℕ, 2 ≤ s ∧ ∀ j : ℕ, s ≤ j →
    ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b →
    ∀ D : ℕ, rangeAt n k D → ∀ c : Bool,
      |exactPairs n a b - secondEstimate n i j a b D c| ≤ ε * capacityAt n := by
  have hh := show 0 < ε/2 by positivity
  obtain ⟨t,ht,ha⟩ := all_rectangles g k hh
  refine ⟨t,ht,?_⟩
  intro i hi
  obtain ⟨s,hs,hb⟩ := ha i hi
  refine ⟨s,hs,?_⟩
  intro j hj
  filter_upwards [hb j hj,compress (by omega : 4 ≤ i) hh]
    with n h1 h2 ev a b hw D hD c
  have h3 := h1 ev a b hw _ _ (in_range hD c)
  refine (abs_sub_le _ (pairedEstimate n i j a b (west c D) (east c D)) _).trans ?_
  refine le_trans (b:=ε/2*capacityAt n + ε/2*capacityAt n) (add_le_add h3 ?_) (by linarith)
  rw [pairedEstimate,secondEstimate,add_sub_add_left_eq_sub]
  exact h2 ev a b hw j D c

#print axioms compress
#print axioms both_tests

end ZwsAudit.Sweep
end
