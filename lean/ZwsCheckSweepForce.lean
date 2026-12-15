import ZwsCheckSweepLateComp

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

lemma full_size (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      (1/4-ε) * capacityAt n ≤ opportunity n (start n) (stop n) := by
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/ε))]
    with n hn h ev
  have h1 : (n:ℝ) ≤ 4 * (Tune.length (start n) (stop n) + 1) := by
    rw [Tune.length,Nat.card_Ioc]
    exact_mod_cast (show n ≤ 4 * ((stop n - start n)+1) by unfold Coupled.stop Coupled.start;omega)
  have h2 := (div_le_iff₀ he).mp h
  have h3 : (1/4-ε)*(n:ℝ) ≤ Tune.length (start n) (stop n) := by linarith
  rw [opportunity,capacityAt,mul_comm (sigma n),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (zero_le_one.trans (sigma_ge hn ev))

def complete (n i j D : ℕ) (c : Bool) := dot n i j (start n) (stop n) D c

theorem forced (g : Global) (k : ℕ) (he : 0 < ε) :
    ∃ t : ℕ, 20 ≤ t ∧ ∀ i : ℕ, t ≤ i → ∃ s : ℕ, 2 ≤ s ∧ ∀ j : ℕ, s ≤ j →
      ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
      ∀ D : ℕ, rangeAt n k D → ∀ c : Bool,
        (1/4-ε) * capacityAt n ≤ -complete n i j D c := by
  have hd : 0 < ε/3 := by positivity
  obtain ⟨t,ht,h⟩ := both_tests g k hd
  refine ⟨t,ht,?_⟩
  intro i hi
  obtain ⟨s,hs,hh⟩ := h i hi
  refine ⟨s,hs,?_⟩
  intro j hj
  filter_upwards [hh j hj,full_size hd,mass_decays hd,eventually_ge_atTop 2]
    with n hb ha hm hn ev hx D hD c
  have hu := (abs_le.mp (hb ev _ _ (full n) D hD c)).1
  rw [secondEstimate,total_pair (by omega : 1 ≤ n)] at hu
  have hv := (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n (α:=ℝ))).trans (hm ev).le
  unfold complete
  linarith only [hu,hv,ha ev]

#print axioms full_size
#print axioms forced

end ZwsAudit.Sweep
end
