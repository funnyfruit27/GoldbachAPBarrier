import ZwsCheckPrimeMarkSupport
import ZwsCheckPrimeMarkSmall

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

def residue (n l j a b : ℕ) :=
  ∑ p ∈ kept n (outer l) j a b, retained n (ceilingAt n (inner l)) p

theorem net_lower (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      ∀ a b, Piece n a b →
        opportunity n a b + residue n l j a b - ε * capacityAt n ≤ exactPairs n a b := by
  have hd : 0 < ε/2 := by positivity
  filter_upwards [payment g hd, small_edge hd,eventually_ge_atTop 3] with l hl h1 hl0
  filter_upwards [hl] with j hj
  filter_upwards [hj,h1,cut_ge_nat (inner l) 4,eventually_ge_atTop 4096]
    with n ha hb hz hn ev a b hw
  have hk : 6 ≤ inner l := by unfold inner;omega
  obtain ⟨_,hy,hq⟩ := scale_safe hk hz
  have hm := signed_sum hn hy hq hw (outer l) j
  have ht := hb ev (kept n (outer l) j a b) (fun _ hp => both_here (mem_filter.mp hp).1)
  have hx := (abs_le.mp (ha ev a b hw _ (wide_ok (by omega : 4 ≤ inner l)
    (by omega : 1 ≤ cut n (inner l))).2)).1
  rw [edgeAt,sum_filter] at ht
  unfold residue
  unfold cutTax at hm
  linarith only [ht,hm,hx]

theorem demand (g : Global) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      centralMass n ≤ ZwsAudit.threshold n →
      (1/4-ε) * capacityAt n ≤ -residue n l j (start n) (stop n) := by
  have hd : 0 < ε/3 := by positivity
  filter_upwards [net_lower g hd] with l hl
  filter_upwards [hl] with j hj
  filter_upwards [hj,full_size hd,mass_decays hd,eventually_ge_atTop 2]
    with n hb ha hm hn ev hx
  have hu := hb ev _ _ (full n)
  rw [total_pair (by omega : 1 ≤ n)] at hu
  have hv := (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n (α:=ℝ))).trans (hm ev).le
  linarith only [hu,hv,ha ev]

#print axioms net_lower
#print axioms demand

end ZwsAudit.PrimeMark
end
