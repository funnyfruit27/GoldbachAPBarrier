import ZwsCheckPrimeMarkEdgePrice
import ZwsCheckPrimeMarkEdgeSignal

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

theorem edge_transfer (g : Global) (ha : α < 1/4) (hb : β < 1/2) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ E ∈ Icc 1 (powerAt n β),
    ∀ v, unitRule E v → ∀ a b, Piece n a b →
      |errorAt n a b - measureX n a b (edgeSignal n D E v)| ≤ ε * logUnit n A := by
  have hh : 0 < ε/3 := by positivity
  filter_upwards [probe_rate g ha hb A 4 hh,uniform_clean g A hh,test_exists 1 A,
    edge_available,eventually_ge_atTop 4096] with n ht hs hv hc hn ev D hd E hy v hw a b hp
  have hm := standard_upper hn
  have hd' := edge_limit (by omega : 1 ≤ n) ha.le (mem_Icc.mp hd).2
  have hi (i : ℕ × ℕ) (hi : i ∈ focusBox D E) :
      i.1 ∈ Icc 1 n ∧ i.2 ∈ Icc 1 E := by
    obtain ⟨h1,h2⟩ := mem_product.mp (mem_erase.mp hi).2
    exact ⟨Icc_subset_Icc_right (by omega : D ≤ n) h1,h2⟩
  have h1 := ht ev D E (mem_Icc.mp hd).2 (mem_Icc.mp hy).2
  have h2 (f : ℕ → ℝ) (hf : ∀ d ∈ Icc 1 n, |f d| ≤ log n ^ 4) :
      broadBound n (boxProbe n D E (dualWeight f v)) (ε/3*logUnit n A) := by
    refine h1 _ fun i h => ?_
    rw [dualWeight,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw.2 _ (hi i h).2)).trans (hf _ (hi i h).1)
  refine (edge_compare hm.2 (mem_Icc.mp hd).1 (mem_Icc.mp hy).1 hw
    (h2 _ (fun d h => (hc d h).1)) (h2 _ (fun d h => (hc d h).2))
    hp (hs ev _ _ hv.1 a b hp)).trans_eq ?_
  ring

def edgeExcess (n D E : ℕ) (v : ℕ → ℝ) :=
  1/4 * capacityAt n + measureX n (start n) (stop n) (edgeSignal n D E v) - limitMass n

theorem edge_rate (g : Global) (ha : α < 1/4) (hb : β < 1/2) (A : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ D ∈ Icc 1 (powerAt n α), ∀ E ∈ Icc 1 (powerAt n β),
    ∀ v, unitRule E v → |edgeExcess n D E v - trueExcess n| ≤ ε * logUnit n A := by
  filter_upwards [edge_transfer g ha hb A (half_pos he),endpoint_rate A (half_pos he),
    eventually_ge_atTop 1] with n hs ht hn ev D hd E hy v hw
  have hh := hs ev D hd E hy v hw _ _ (full n)
  rw [errorAt,total_pair hn] at hh
  rw [edgeExcess,trueExcess,sub_sub_sub_cancel_right,abs_le]
  constructor <;> linarith only [abs_le.mp hh,abs_le.mp (ht ev)]

#print axioms edge_transfer
#print axioms edge_rate

end ZwsAudit.PrimeMark
end
