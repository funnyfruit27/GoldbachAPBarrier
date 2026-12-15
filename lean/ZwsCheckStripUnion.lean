import ZwsCheckStripCatch

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Strip
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def ThinEstimate (C : ℝ) : Prop :=
  ∀ {z x y R : ℕ}, 4 ≤ z → z ≤ x → 1 ≤ R → y ≤ 2*x*R^2 →
    ∑ q ∈ later x y, (q:ℝ)⁻¹ ≤ unitRate C z R

lemma one_column (ht : 1 ≤ t) (hR : 1 ≤ R) (hQ : (Q*R)^2 ≤ n)
    (hn : 2 ≤ n) (ev : Even n) (hz : 4 ≤ z) (hy : z^12 ≤ n)
    (hg : ∀ p ∈ U, Twins.both n z p) (hc : ThinEstimate C) :
    ∑ q ∈ options Q R t z, countAt U t q ≤ (Twins.scale n z / t)*unitRate C z R := by
  have hs := scale_nonneg hn ev z
  have hh := hc hz (show z ≤ loCut Q R t z from le_max_left ..) hR (options_bound hz ht hR Q)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ Twins.scale n z / t))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hp,_,_,h⟩ := (inside ht hR).mp hq
  have h0 := discount hn ev hz hy hg (Nat.mul_pos ht hp.pos)
    ((Nat.pow_le_pow_left h 2).trans hQ)
  rw [Nat.cast_mul,div_mul_eq_div_div,div_eq_mul_inv _ (q:ℝ)] at h0
  exact h0

theorem fringe_cost (hR : 1 ≤ R) (hu : R ≤ Q) (hQ : (Q*R)^2 ≤ n) (hn : 2 ≤ n)
    (ev : Even n) (hz : 4 ≤ z) (hy : z^12 ≤ n) (hg : ∀ p ∈ U, Twins.both n z p)
    (hs : ∀ p ∈ U, Squarefree p) (hc : ThinEstimate C) :
    ((fringe Q R U).card:ℝ) ≤ Twins.scale n z * unitRate C z R * eulerCost (later z n) 1 := by
  refine (union_bound hR hu hg hs).trans ?_
  rw [← price_sets,mul_sum]
  refine sum_le_sum fun V hV => ?_
  have ht := mod_pos (fun q hq => later_prime z n q ((mem_powerset.mp hV) hq))
  refine (one_column ht hR hQ hn ev hz hy hg hc).trans_eq ?_
  rw [one_pow,one_pow]
  ring

#print axioms fringe_cost

end ZwsAudit.Strip
end
