import ZwsCheckPrimeMarkTags

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.PrimeMark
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

lemma outer_grows : Tendsto outer atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop m] with l hl
  unfold outer
  omega

theorem payment (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
    ∀ a b, Piece n a b → ∀ D, D*(cut n (inner l))^4 ≤ standard n →
      |exactPairs n a b - (opportunity n a b + adjustedSum n (outer l) j a b D)| ≤
        ε * capacityAt n := by
  obtain ⟨C,_,hc⟩ := Crown.signed_rate g
  obtain ⟨K,_,hk⟩ := wide_rate g
  filter_upwards [outer_grows.eventually (Crown.rate_small (C+K) he),
    outer_grows.eventually (eventually_ge_atTop 30)] with l h1 h2
  filter_upwards [hc _ h2,hk _ _ h2 (spare l)] with j h3 h4
  filter_upwards [h3,h4,eventually_ge_atTop 2] with n ha hb hn ev a b hw D hD
  refine (abs_sub_le _ (Strip.estimate n (outer l) j a b) _).trans ?_
  have hm := transfer (hb ev a b hw) hD
  have he := mul_le_mul_of_nonneg_right h1.le (capacity_nonneg hn ev)
  rw [Strip.estimate,add_sub_add_left_eq_sub]
  exact (add_le_add (ha ev a b hw) hm).trans (by linarith only [he])

theorem forced_loss (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
    centralMass n ≤ ZwsAudit.threshold n →
      ∀ D, D*(cut n (inner l))^4 ≤ standard n →
      (1/4-ε)*capacityAt n ≤ -adjustedSum n (outer l) j (start n) (stop n) D := by
  have hd : 0 < ε/3 := by positivity
  filter_upwards [payment g hd] with l hl
  filter_upwards [hl] with j hj
  filter_upwards [hj,full_size hd,mass_decays hd,eventually_ge_atTop 2]
    with n hb ha hm hn ev hx D hD
  have hu := (abs_le.mp (hb ev _ _ (full n) D hD)).1
  rw [total_pair (by omega : 1 ≤ n)] at hu
  have hv := (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n (α:=ℝ))).trans (hm ev).le
  linarith only [hu,hv,ha ev]

#print axioms outer_grows
#print axioms payment
#print axioms forced_loss

end ZwsAudit.PrimeMark
end
