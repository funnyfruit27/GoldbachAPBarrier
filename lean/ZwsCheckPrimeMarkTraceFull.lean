import ZwsCheckPrimeMarkTraceWide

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

def wideCut (n : ℕ) := ⌈√(n:ℝ)⌉₊

lemma wide_limit (h : frameAt n) :
    1 ≤ wideCut n ∧ 5*(log n + 16*wideCut n)+traceLoss n (wideCut n) ≤ 230*apErr n := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (by have := h.large;omega : 1 ≤ n)
  have hr : 1 ≤ √(n:ℝ) := by simpa using Real.sqrt_le_sqrt hn
  have hs : √(n:ℝ) ≤ (wideCut n:ℝ) := Nat.le_ceil _
  have hd := hr.trans hs
  have hu : (wideCut n:ℝ) < √(n:ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hh : (n:ℝ)/(wideCut n:ℝ) ≤ √(n:ℝ) := by
    rw [div_le_iff₀ (by linarith only [hd] : (0:ℝ) < wideCut n)]
    exact (Real.mul_self_sqrt (by positivity : 0 ≤ (n:ℝ))).symm.le.trans
      (mul_le_mul_of_nonneg_left hs (by positivity))
  have hl : 1 ≤ log n := by linarith only [h.high]
  have h1 : 1 ≤ apErr n := one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hl)
  have h2 : √(n:ℝ) ≤ apErr n := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)
  have h3 : log n ≤ apErr n := (show log n ≤ log n ^2 by nlinarith only [hl]).trans
    (le_mul_of_one_le_left (sq_nonneg _) hr)
  exact ⟨by exact_mod_cast hd,by unfold traceLoss;linarith only [h1,h2,h3,hh,hu]⟩

theorem theta_all (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, TableAll n ZwsAudit.theta (C*apErr n) := by
  obtain ⟨c,hc,ht⟩ := theta_table g
  refine ⟨c+230,by positivity,?_⟩
  filter_upwards [ht,eventually_ge_atTop 72,logNatTop.eventually (eventually_ge_atTop 8)]
    with n hh hn hL q hq y
  have hw := (Coupled.full n).frame hn hL
  have h0 : 0 ≤ apErr n := by unfold apErr;positivity
  rw [add_mul]
  by_cases hx : q ≤ Coupled.start n
  · exact (hh q hq hx y).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨B,_,rfl⟩ := grid_lift hq n y
  have hi := wide_limit hw
  exact ((wide_bound hw (lt_of_not_ge hx) B _ hi.1).trans hi.2).trans
    (le_add_of_nonneg_left (by positivity))

#print axioms wide_limit
#print axioms theta_all

end ZwsAudit.PrimeMark
end
