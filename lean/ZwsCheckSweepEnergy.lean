import ZwsCheckSweepWide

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

def tailAt (Q D p : ℕ) :=
  ∑ d ∈ p.divisors, if D < d ∧ d ≤ Q then mob d * (log p-log d) else 0

lemma tail_eq (h : D ≤ Q) (p : ℕ) : plain Q p - plain D p = tailAt Q D p := by
  rw [plain,plain,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d ≤ D
  · simp [hd,hd.trans h,not_lt.mpr hd]
  simp [hd,lt_of_not_ge hd,mul_ite]

theorem swing_eq (h : D ≤ standard n) (i j : ℕ) :
    swing n i j D false = ∑ p ∈ rows n i j, tailAt (standard n) D p ^ 2 := by
  refine sum_congr rfl fun p _ => ?_
  simp [atSide,tail_eq h]

def Narrow : Prop :=
  ∃ k : ℕ, 5 ≤ k ∧ ∃ δ : ℝ, 0 < δ ∧
  ∀ t : ℕ, ∃ i : ℕ, t ≤ i ∧ ∀ s : ℕ, ∃ j : ℕ, s ≤ j ∧
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n →
      (∑ p ∈ rows n i j, tailAt (standard n) (ceilingAt n k) p ^ 2) ≤
        (1-δ) * capacityAt n + overlap n i j (ceilingAt n k) false

theorem via_tail (g : Global) (h : Narrow) : Sieve.Original := by
  apply Sieve.goal_of_escape
  obtain ⟨k,hk,δ,hd,ha⟩ := h
  obtain ⟨t,_,h1⟩ := energy g k (show 0 < δ/2 by positivity)
  obtain ⟨i,hi,h2⟩ := ha t
  obtain ⟨s,_,h3⟩ := h1 i hi
  obtain ⟨j,hj,h4⟩ := h2 s
  filter_upwards [h3 j hj,h4,cut_large k 0 1,eventually_ge_atTop 2]
    with n hu hv hB hn ev hg
  by_contra! hm
  rw [pow_zero,mul_one] at hB
  have hh := hu ev hm _ (wide_ok (by omega) (by exact_mod_cast hB)) false
  rw [swing_eq (show ceilingAt n k ≤ standard n from Nat.div_le_self ..)] at hh
  have hp : 0 < capacityAt n := mul_pos (zero_lt_one.trans_le (sigma_ge hn ev)) (by positivity)
  linarith only [hh,hv ev hg,mul_pos hd hp]

#print axioms tail_eq
#print axioms swing_eq
#print axioms via_tail

end ZwsAudit.Sweep
end
