import ZwsCheckCrownUniform

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Crown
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
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def common (n i j : ℕ) :=
  roster n i j (start n) (stop n) (screen (border n i)) (screen (border n i))

lemma member (hp : p ∈ common n i j) : p ∈ rows n i j :=
  (mem_filter.mp hp).1

lemma avoids (hp : p ∈ common n i j) : Twins.both n (border n i) p := by
  obtain ⟨hh,h1,h2⟩ := mem_filter.mp hp
  have ht := both_here (mem_filter.mp hh).1
  exact ⟨ht.1,ht.2.1,screen_pass h1,screen_pass h2⟩

def whole (n i j : ℕ) := ∑ p ∈ common n i j, modelValue n p

theorem deficit (g : Global) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      Even n → centralMass n ≤ ZwsAudit.threshold n →
      (1/4-ε)*capacityAt n ≤ -whole n i j := by
  have hd : 0 < ε/3 := by positivity
  obtain ⟨C,_,h⟩ := uniform g
  filter_upwards [eventually_ge_atTop 30,rate_small C hd] with i hi hc
  filter_upwards [h i hi] with j hj
  filter_upwards [hj,full_size hd,mass_decays hd,eventually_ge_atTop 2]
    with n hb ha hm hn ev hx
  have hu := (abs_le.mp (hb ev _ _ (full n) _ _ (screen_bound _) (screen_bound _))).1
  rw [adj,total_pair (by omega : 1 ≤ n)] at hu
  have hv := (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n (α:=ℝ))).trans (hm ev).le
  have hs := mul_le_mul_of_nonneg_right hc.le (capacity_nonneg hn ev)
  change (1/4-ε)*capacityAt n ≤
    -flagged n i j (start n) (stop n) (screen (border n i)) (screen (border n i))
  linarith only [hu,hv,ha ev,hs]

#print axioms avoids
#print axioms deficit

end ZwsAudit.Crown
end
