import ZwsCheckCoupledMain

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Windows
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def portion (Y T : ℝ) := Icc 1 ⌊Y⌋₊ \ Icc 1 ⌊Y / exp T⌋₊
def early (n : ℕ) (T : ℝ) := Icc 1 ⌊√(n:ℝ) / exp T⌋₊
def late (n : ℕ) (T : ℝ) := portion √(n:ℝ) T

theorem early_sub (n : ℕ) (ht : 0 ≤ T) : early n T ⊆ band n :=
  Icc_subset_Icc le_rfl (Nat.floor_mono (div_le_self (by positivity) (Real.one_le_exp ht)))

theorem late_sub (n : ℕ) (T : ℝ) : late n T ⊆ band n :=
  sdiff_subset

lemma size_early (n : ℕ) (T : ℝ) :
    ((early n T).card:ℝ) ≤ √(n:ℝ) / exp T := by
  rw [early,Nat.card_Icc]
  simp only [Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)

lemma size_band (n : ℕ) : ((band n).card:ℝ) ≤ √(n:ℝ) := by
  rw [band,Nat.card_Icc]
  simp only [Nat.add_sub_cancel]
  exact Nat.floor_le (by positivity)

lemma portion_spec {Y : ℝ} (hy : 0 ≤ Y) (d : ℕ) :
    d ∈ portion Y T ↔ 1 ≤ d ∧ (d:ℝ) ≤ Y ∧ Y / exp T < d := by
  rw [portion,Finset.mem_sdiff,mem_Icc,mem_Icc,Nat.le_floor_iff hy,Nat.le_floor_iff (by positivity)]
  grind

theorem late_form (hn : 1 < n) (h : d ∈ late n T) :
    form d n ≤ 32 * T ^ 5 / log n ^ 4 := by
  obtain ⟨h₁,_,h₂⟩ := (portion_spec (sqrt_nonneg (n:ℝ)) d).mp h
  have hh : d ∈ band n := late_sub n T h
  have hp : 0 < ratio n d := by unfold ratio; positivity
  have he : log (ratio n d) ≤ T := by
    apply (log_le_iff_le_exp hp).mpr
    rw [ratio,div_le_iff₀ (by positivity : (0:ℝ)<d),mul_comm]
    exact (div_lt_iff₀ (exp_pos T)).mp h₂ |>.le
  rw [form_eq hn hh]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg (in_band hh).2.2) he 5)
      (by norm_num)) (by positivity)

#print axioms size_early
#print axioms portion_spec
#print axioms late_form

end ZwsAudit.Windows
end
