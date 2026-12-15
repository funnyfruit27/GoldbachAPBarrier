import ZwsCheckSweepAway

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Sweep
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

variable {A : Basket} {F : Finset (ℕ × ℕ)} {f u : ℕ → ℝ} {w : ℕ × ℕ → ℝ} {v : ℕ × ℕ}

def distribution (n i j k a b : ℕ) (ε : ℝ) :=
  ∀ F w, Allowed n i k F → disk F w →
    |testSum F w n (kept n i j a b) (modelValue n)| ≤ ε * capacityAt n

lemma variation_bound (h : distribution n i j k a b ε) (hf : Allowed n i k F) :
    variation F n (kept n i j a b) (modelValue n) ≤ ε * capacityAt n :=
  by_tests fun w hw => h F w hf hw

theorem project (g : Global) (k : ℕ) (he : 0 < ε) :
    ∃ t : ℕ, 20 ≤ t ∧ ∀ i : ℕ, t ≤ i → ∃ s : ℕ, 2 ≤ s ∧ ∀ j : ℕ, s ≤ j →
      ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b → distribution n i j k a b ε := by
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨t,ht,h⟩ := refined_test g k h3
  refine ⟨t,ht,?_⟩
  intro i hi
  have h4 : 4 ≤ i := by omega
  obtain ⟨s,hs,h1⟩ := away h4 h3
  refine ⟨s,hs,?_⟩
  intro j hj
  filter_upwards [h i hi,h1 j hj,typical_test h4 j h3] with n ha hb hc ev a b hw
  intro F w hf hd
  have hx := abs_sub_le (0:ℝ) (signedTest F w n (refined n i a b))
    (signedTest F w n (kept n i j a b))
  have hy := abs_sub_le (0:ℝ) (signedTest F w n (kept n i j a b))
    (testSum F w n (kept n i j a b) (modelValue n))
  simp only [zero_sub,abs_neg] at hx hy
  exact hy.trans ((add_le_add
    (hx.trans (add_le_add (ha ev a b hw F w hf hd) (hb ev a b hw hf hd)))
    (hc ev a b hf hd)).trans_eq (by ring))

theorem variation_small (g : Global) (k : ℕ) (he : 0 < ε) :
    ∃ t : ℕ, 20 ≤ t ∧ ∀ i : ℕ, t ≤ i → ∃ s : ℕ, 2 ≤ s ∧ ∀ j : ℕ, s ≤ j →
      ∀ᶠ n : ℕ in atTop, Even n → ∀ a b, Piece n a b → ∀ F, Allowed n i k F →
      variation F n (kept n i j a b) (modelValue n) ≤ ε * capacityAt n := by
  obtain ⟨t,ht,h⟩ := project g k he
  refine ⟨t,ht,?_⟩
  intro i hi
  obtain ⟨s,hs,hh⟩ := h i hi
  refine ⟨s,hs,?_⟩
  intro j hj
  filter_upwards [hh j hj] with n hu ev a b hw F hf
  exact variation_bound (hu ev a b hw) hf

#print axioms project
#print axioms variation_small

end ZwsAudit.Sweep
end
