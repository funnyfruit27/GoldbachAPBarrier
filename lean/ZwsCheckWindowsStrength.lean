import ZwsCheckWindowsTest

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Windows
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter
open scoped Topology
open ZwsAudit.Hinge hiding band
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open ZwsAudit.Coupled

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma surplus_of_joint {F : Tiles} (hn : 1 ≤ n) (hf : lawful n F)
    (h0 : 0 < limitMass n) (hc : 0 < C) (hd : 0 < Z)
    (ha : variation n F ≤ C * scale n (breadth n F.card))
    (hs : limitMass n + (C+Z) * scale n (breadth n F.card) < total n F) :
    limitMass n + Z * scale n (breadth n 1) < n * centralMass n := by
  have hj : 1 ≤ F.card := by
    by_contra! h
    have he : F = ∅ := card_eq_zero.mp (by omega)
    rw [he,total,sum_empty] at hs
    have hx : 0 ≤ (C+Z) * scale n (breadth n (∅ : Tiles).card) := by
      unfold scale
      positivity
    linarith
  have hl := mul_le_mul_of_nonneg_left (monotone_scale n hj) hd.le
  linarith only [hl,total_upper hn hf,hs,ha]

theorem to_surplus (g : Global) (h : Remaining) : Surplus := by
  obtain ⟨C,hC,he⟩ := uniform g
  intro D hD
  filter_upwards [he,h (C+D) (by positivity),eventually_ge_atTop 2,
    logNatTop.eventually (eventually_ge_atTop 1)] with n ha hb hn hl ev hg
  obtain ⟨F,hf,hu,hs⟩ := hb ev hg
  exact surplus_of_joint (by omega) hf (positive_limit hn hl ev) hC hD (ha F hf hu) hs

theorem strength (g : Global) : Remaining ↔ Surplus :=
  ⟨to_surplus g,fun h => of_single (to_single g h)⟩

theorem single_iff (g : Global) : Remaining ↔ Single :=
  ⟨fun h => to_single g (to_surplus g h),of_single⟩

theorem escape (g : Global) (h : Remaining) :
    ∀ᶠ n : ℕ in atTop, Even n → LocalGRH n → ZwsAudit.threshold n < centralMass n := by
  filter_upwards [to_surplus g h 1 zero_lt_one,eventually_ge_atTop 2] with n hv hn ev hg
  have h0 : 0 ≤ scale n (breadth n 1) := by unfold scale; positivity
  have hb := hv ev hg
  rw [limitMass,one_mul] at hb
  exact lt_of_mul_lt_mul_left ((le_add_of_nonneg_right h0).trans_lt hb) (by positivity)

theorem bridge (g : Global) (h : Remaining) : Sieve.Original :=
  Sieve.goal_of_escape (escape g h)

#print axioms to_surplus
#print axioms strength
#print axioms single_iff
#print axioms escape
#print axioms bridge

end ZwsAudit.Windows
end
