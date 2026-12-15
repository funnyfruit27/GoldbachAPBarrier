import ZwsCheckPrimeMarkCompact
import ZwsCheckPrimeMarkAllCap

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept cut
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest coeff
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center hiding bill raw peak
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
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem two_sides (g : Global) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
        c*2^(primaryLevel l)*capacityAt n ≤ lows n l j ∧
        c*2^(primaryLevel l)*capacityAt n ≤ -highs n l j ∧
        |lows n l j + highs n l j| ≤ C*capacityAt n := by
  obtain ⟨C,hC,h⟩ := collective_bounded g
  obtain ⟨c,hc,ht⟩ := compact_positive g
  refine ⟨c/2,C,by positivity,hC,?_⟩
  filter_upwards [h,ht,primary_grows.eventually (exp_gain hc (2*C))] with l h1 h2 h3
  filter_upwards [h1,eventually_ge_atTop 6] with j hj hj0
  filter_upwards [hj,h2 j hj0,eventually_ge_atTop 2] with n ha hb hn ev
  have h4 := capacity_nonneg hn ev
  have h5 := ha ev
  rw [← exact_split] at h5
  exact ⟨by linarith only [hb ev,mul_nonneg (by positivity : 0 ≤ c*2^(primaryLevel l)) h4],
    by linarith only [hb ev,(abs_le.mp h5).2,mul_le_mul_of_nonneg_right h3 h4],h5⟩

theorem cancellation (g : Global) (he : 0 < ε) (T : ℝ) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      T*capacityAt n < -highs n l j ∧ 0 < lows n l j ∧
      |(-highs n l j) / lows n l j - 1| < ε := by
  obtain ⟨c,C,hc,_,h⟩ := two_sides g
  filter_upwards [h,primary_grows.eventually (exp_gain hc (T+1)),
    primary_grows.eventually (exp_gain hc (C/ε+1))] with l hl h1 h2
  filter_upwards [hl] with j hj
  filter_upwards [hj,eventually_ge_atTop 2] with n hn hn2 ev
  have hv : 0 < capacityAt n :=
    mul_pos (zero_lt_one.trans_le (sigma_ge hn2 ev)) (by exact_mod_cast (by omega : 0 < n))
  obtain ⟨ha,hb,hh⟩ := hn ev
  have hx : 0 < lows n l j := lt_of_lt_of_le (by positivity) ha
  refine ⟨(mul_lt_mul_of_pos_right (by linarith only [h1] : T < c*2^(primaryLevel l)) hv).trans_le hb,hx,?_⟩
  have hd := (div_lt_iff₀ he).mp (by linarith only [h2] : C/ε < c*2^(primaryLevel l))
  have hi : |lows n l j + highs n l j| < ε*lows n l j := by
    exact hh.trans_lt ((mul_lt_mul_of_pos_right hd hv).trans_le
      (by linarith only [mul_le_mul_of_nonneg_left ha he.le]))
  rw [abs_lt] at hi ⊢
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hx]
    linarith only [hi.2]
  rw [sub_lt_iff_lt_add,div_lt_iff₀ hx]
  linarith only [hi.1]

theorem central_excess (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      centralMass n ≤ ZwsAudit.threshold n →
      lows n l j + (1/4-ε)*capacityAt n ≤ -highs n l j := by
  filter_upwards [deficit g he] with l hl
  filter_upwards [hl] with j hj
  filter_upwards [hj] with n hn ev hm
  have hd := hn ev hm
  rw [← exact_split] at hd
  linarith only [hd]

def RemainingLarge : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ l : ℕ in atTop, ∃ᶠ j : ℕ in atTop,
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
      -highs n l j < lows n l j + (1/4-ε)*capacityAt n

theorem bridge_large (g : Global) (h : RemainingLarge) : Sieve.Original := by
  apply Sieve.goal_of_escape
  obtain ⟨ε,he,h0⟩ := h
  obtain ⟨l,hl,h1⟩ := (h0.and_eventually (central_excess g he)).exists
  obtain ⟨j,hj,h2⟩ := (hl.and_eventually h1).exists
  filter_upwards [hj,h2] with n h3 h4 ev hg
  exact lt_of_not_ge fun hm => (h3 ev hg).not_ge (h4 ev hm)

#print axioms two_sides
#print axioms cancellation
#print axioms central_excess
#print axioms bridge_large

end ZwsAudit.PrimeMark
end
