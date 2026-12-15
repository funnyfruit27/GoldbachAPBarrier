import ZwsCheckPrimeMarkLawInterval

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

lemma power_step (ha : α < β) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * powerAt n α ≤ powerAt n β := by
  filter_upwards [logs_small 0 C (sub_pos.mpr ha),eventually_ge_atTop 1] with n h hn
  rw [pow_zero,mul_one] at h
  refine Nat.le_floor ?_
  rw [Nat.cast_mul,show (n:ℝ)^β = (n:ℝ)^(β-α)*(n:ℝ)^α by
    rw [← Real.rpow_add (by positivity : 0 < (n:ℝ)),sub_add_cancel]]
  exact mul_le_mul h (Nat.floor_le (by positivity)) (by positivity) (by positivity)

lemma width_covered (ha : 1/4 < α) :
    ∀ᶠ n : ℕ in atTop, 8*standard n ≤ powerAt n α ∧ gateCut n ≤ standard n := by
  filter_upwards [power_step ha 8,lattice_cut_below 2] with n h1 h2
  rw [std_cut]
  refine ⟨?_,h2⟩
  rw [cut_as_power]
  norm_num [powerAt] at h1 ⊢
  exact h1

lemma dvd_at (hd : 1 ≤ d) (hh : d ≤ powerAt n α) : d ∣ lawMod n α :=
  Nat.dvd_factorial hd hh

theorem law_grid (ha : 1/4 < α) :
    ∀ᶠ n : ℕ in atTop, (∀ d ∈ Icc 1 (8*standard n), d ∣ lawMod n α) ∧
      ∀ D, ∀ z ∈ latticeBox n D, latticeMod z ∣ lawMod n α := by
  filter_upwards [width_covered ha] with n h
  obtain ⟨hh,hg⟩ := h
  refine ⟨fun d hd => dvd_at (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans hh),?_⟩
  intro D z hz
  simp only [latticeBox,mem_product,mem_Ioc,mem_Icc] at hz
  exact Nat.lcm_dvd (dvd_at (by omega) (by omega))
    (Nat.lcm_dvd (dvd_at (by omega) (by omega)) (dvd_at (by omega) (by omega)))

#print axioms power_step
#print axioms width_covered
#print axioms dvd_at
#print axioms law_grid

end ZwsAudit.PrimeMark
end
