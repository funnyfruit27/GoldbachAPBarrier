import ZwsCheckSweepForce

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

def rows (n i j : ℕ) := kept n i j (start n) (stop n)

def swing (n i j D : ℕ) (c : Bool) := ∑ p ∈ rows n i j,
  (plain (standard n) p - plain D (atSide c n p))^2

def overlap (n i j D : ℕ) (c : Bool) := ∑ p ∈ rows n i j,
  (plain (standard n) p + plain D (atSide c n p))^2

theorem polarization (n i j D : ℕ) (c : Bool) :
    swing n i j D c - overlap n i j D c = -4 * complete n i j D c := by
  rw [swing,overlap,← sum_sub_distrib,complete,dot,mul_sum]
  exact sum_congr rfl fun p _ => by unfold interaction;ring

lemma swing_lower (n i j D : ℕ) (c : Bool) :
    -4 * complete n i j D c ≤ swing n i j D c := by
  rw [← polarization]
  exact sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)

theorem energy (g : Global) (k : ℕ) (he : 0 < ε) :
    ∃ t : ℕ, 20 ≤ t ∧ ∀ i : ℕ, t ≤ i → ∃ s : ℕ, 2 ≤ s ∧ ∀ j : ℕ, s ≤ j →
      ∀ᶠ n : ℕ in atTop, Even n → centralMass n ≤ ZwsAudit.threshold n →
      ∀ D : ℕ, rangeAt n k D → ∀ c : Bool,
        (1-ε) * capacityAt n + overlap n i j D c ≤ swing n i j D c := by
  obtain ⟨t,ht,h⟩ := forced g k (by positivity : 0 < ε/4)
  refine ⟨t,ht,?_⟩
  intro i hi
  obtain ⟨s,hs,hh⟩ := h i hi
  refine ⟨s,hs,?_⟩
  intro j hj
  filter_upwards [hh j hj] with n hb ev hm D hD c
  linarith only [polarization n i j D c,hb ev hm D hD c]

#print axioms polarization
#print axioms energy

end ZwsAudit.Sweep
end
