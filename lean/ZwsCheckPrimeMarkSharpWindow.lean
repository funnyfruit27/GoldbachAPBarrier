import ZwsCheckPrimeMarkSharpTail
import ZwsCheckPrimeMarkSharpParams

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

theorem sharp_window (g : Global) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X ≤ n → n ≤ 2*X → Even n →
    ∀ a b : ℕ, Frame n a b → ∀ S : ℝ, 1 ≤ S → S ≤ (X:ℝ)^(1/8:ℝ) →
    n ∉ sharpBad X S a b →
    S * |sharpMass n a b - opportunity n a b| ≤ 3*(n:ℝ) := by
  filter_upwards [tail_budget,frame_budget g] with X h k
  intro n hn hu he a b hw S hs hr ho
  have sp : 0 < S := zero_lt_one.trans_le hs
  have ht := h n hn hu he S sp.le hr
  have hv := k n hn hu a b hw S sp.le hr
  have hh : |sharpConv X a b n| < (X:ℝ)/S/256 := by
    exact lt_of_not_ge fun hg => ho (mem_filter.mpr ⟨mem_range.mpr (by omega),hg⟩)
  have hh' : S*|sharpConv X a b n| ≤ n := by
    have hxn : (X:ℝ) ≤ n := by exact_mod_cast hn
    have hf := (lt_div_iff₀ sp).mp ((lt_div_iff₀ (by norm_num : (0:ℝ)<256)).mp hh)
    linarith only [hf,hxn,Nat.cast_nonneg (α:=ℝ) n]
  have hb := hw.upper
  have hl := hw.large
  unfold sharpConv at hh'
  rw [window_exact (by omega) (by omega)] at hh'
  have ht' : S*|((b-a:ℕ):ℝ)*(truncSigma n (SparseMid.level X)-sigma n)| ≤ n := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_left_comm]
    apply (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (b-a))).trans
    rw [mul_one]
    exact_mod_cast (show b-a ≤ n by omega)
  rw [opportunity,Tune.length,Nat.card_Ioc]
  rw [← abs_of_pos sp, ← abs_mul] at hh' ht' hv ⊢
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hh',abs_le.mp ht',abs_le.mp hv]

#print axioms sharp_window

end ZwsAudit.PrimeMark
end
