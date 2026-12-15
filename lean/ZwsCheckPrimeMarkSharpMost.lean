import ZwsCheckPrimeMarkSharpTune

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

def SharpFew (A : ℕ) (P : ℕ → Prop) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∃ U : Finset ℕ, U ⊆ Windows.block X ∧
    (U.card:ℝ) ≤ K * √(X:ℝ) * log X^A ∧
    ∀ n : ℕ, X ≤ n → n ≤ 2*X → Even n → n ∉ U → P n

lemma SharpFew.lift {P R : ℕ → Prop} (h : SharpFew A P)
    (hr : ∀ᶠ n : ℕ in atTop, Even n → P n → R n) : SharpFew A R := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hr
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop k,h] with X hx hv
  obtain ⟨S,hS,hc,hs⟩ := hv
  exact ⟨S,hS,hc,fun n hn hu ev ho => hk n (hx.trans hn) ev (hs n hn hu ev ho)⟩

def CentralUniform (n B : ℕ) (ε : ℝ) :=
  (∀ a b : ℕ, Piece n a b → |exactPairs n a b - opportunity n a b| ≤ ε*logUnit n B) ∧
  |centerDeficit n| ≤ ε*logUnit n B

theorem center_sharp (g : Global) (B : ℕ) (he : 0 < ε) :
    SharpFew (8+5*B) (fun n => CentralUniform n B ε) := by
  obtain ⟨K,hk,h⟩ := mesh_all g
  have hc : 0 < meshCoeff B ε := by unfold meshCoeff; positivity
  refine ⟨K*(meshCoeff B ε+1)^5,by positivity,?_⟩
  filter_upwards [h,mesh_tune B he,eventually_ge_atTop 2] with X hx ht hx'
  obtain ⟨s,hs,hq,hw,hi⟩ := ht
  obtain ⟨U,hu,hm,hr⟩ := hx s hs hq
  refine ⟨U,hu,hm.trans ?_,?_⟩
  · have hn : 0 ≤ SparseMid.rate X := by unfold SparseMid.rate; positivity
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hw 5)
      (mul_nonneg hk.le hn)).trans_eq
    rw [SparseMid.rate,pow_add,mul_comm 5 B,pow_mul]
    ring
  intro n hn hn' ev ho
  have ha := hr n hn hn' ev ho
  have hi' := hi n hn hn'
  refine ⟨fun a b hab => mesh_log_bound hs (hx'.trans hn) ev hi' ?_,
    mesh_log_bound hs (hx'.trans hn) ev hi' ha.2⟩
  linarith only [ha.1 a b hab,capacity_nonneg (hx'.trans hn) ev]

theorem loss_sharp_joint (g : Global) (ha : α < 1/4) (B : ℕ) (he : 0 < ε) :
    SharpFew (8+5*B) (fun n => CentralUniform n B (ε/2) ∧
      ∀ D ∈ Icc 1 (powerAt n α), ∀ H ∈ Icc 1 (powerAt n α),
      |loss n D H| ≤ ε * logUnit n B) := by
  refine (center_sharp g B (half_pos he)).lift ?_
  filter_upwards [loss_rate g ha B (half_pos he)] with n h ev hv
  refine ⟨hv,fun D hd H hh => ?_⟩
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hv.2,abs_le.mp (h ev D hd H hh)]

#print axioms SharpFew.lift
#print axioms center_sharp
#print axioms loss_sharp_joint

end ZwsAudit.PrimeMark
end
