import ZwsCheckPrimeMarkLossBlocks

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

def FewBad (A : ℕ) (P : ℕ → Prop) :=
  ∀ᶠ X : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ Windows.block X ∧ (S.card:ℝ) ≤ X/log X^A ∧
    ∀ n : ℕ, X ≤ n → n ≤ 2*X → Even n → n ∉ S → P n

theorem FewBad.lift {P R : ℕ → Prop} (h : FewBad A P)
    (hr : ∀ᶠ n : ℕ in atTop, Even n → P n → R n) : FewBad A R := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hr
  unfold FewBad at *
  filter_upwards [eventually_ge_atTop k,h] with X hx hv
  obtain ⟨S,hS,hc,hs⟩ := hv
  exact ⟨S,hS,hc,fun n hn hu ev ho => hk n (hx.trans hn) ev (hs n hn hu ev ho)⟩

theorem center_typical (A B : ℕ) (he : 0 < ε) :
    FewBad A (fun n => |centerDeficit n| ≤ ε * logUnit n B) := by
  have hv : 0 < ε/3 := by positivity
  obtain ⟨a,ha⟩ := eventually_atTop.mp (endpoint_rate B hv)
  obtain ⟨b,hb⟩ := eventually_atTop.mp (loss_diag B hv)
  unfold FewBad
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop a,eventually_ge_atTop b,
    dyad_price B hv,Windows.all_intervals A (B+1)] with X hx hu hw hf hg
  obtain ⟨S,hs,hc,h⟩ := hg
  refine ⟨S,hs,hc,?_⟩
  intro n hn ht ev ho
  have h1 := (h n hn ht ev ho _ _ (full n).sorted (by unfold stop;omega)).trans (hf n hn ht ev)
  have h2 := center_official (hx.trans hn) h1 (ha n (hu.trans hn) ev) (hb n (hw.trans hn) ev)
  linarith only [h2]

theorem loss_typical (g : Global) (ha : α < 1/4) (A B : ℕ) (he : 0 < ε) :
    FewBad A (fun n => ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      |loss n D H| ≤ ε * logUnit n B) := by
  refine (center_typical A B (half_pos he)).lift ?_
  filter_upwards [loss_rate g ha B (half_pos he)] with n h ev hv D hd H hh
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hv,abs_le.mp (h ev D hd H hh)]

#print axioms FewBad.lift
#print axioms center_typical
#print axioms loss_typical

end ZwsAudit.PrimeMark
end
