import ZwsCheckPrimeMarkTraceWindow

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

lemma strip_theta (hn : 1 ≤ n) (B q : ℕ) :
    gridResidue n ZwsAudit.theta (B:ZMod q) =
      thetaAP (Coupled.stop n) q B - thetaAP (Coupled.start n) q B := by
  let T (j : ℕ) := (Ioc 0 j).filter fun p => p.Prime ∧ p ≡ B [MOD q]
  have ht : T (Coupled.start n) ⊆ T (Coupled.stop n) := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Ioc_subset_Ioc le_rfl (Coupled.full n).sorted hp,h⟩
  have hs : (central n).filter (fun p => p.Prime ∧ p ≡ B [MOD q]) =
      T (Coupled.stop n) \ T (Coupled.start n) := by
    rw [Coupled.central_eq hn]
    ext p
    simp only [T,Finset.mem_sdiff,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨⟨⟨by omega,h2⟩,h3⟩,fun h => h1.not_ge h.1.2⟩
    rintro ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
    exact ⟨⟨lt_of_not_ge (fun h => h4 ⟨⟨h1,h⟩,h3⟩),h2⟩,h3⟩
  have he : gridResidue n ZwsAudit.theta (B:ZMod q) =
      ∑ p ∈ (central n).filter (fun p => p.Prime ∧ p ≡ B [MOD q]), Real.log p := by
    rw [gridResidue,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    simp only [ZMod.natCast_eq_natCast_iff,ZwsAudit.theta]
    split_ifs <;> simp_all
  rw [he,hs,sum_sdiff_eq_sub ht,thetaAP_eq_sum_Ioc,thetaAP_eq_sum_Ioc,
    Nat.floor_natCast,Nat.floor_natCast]

lemma no_strip (hn : 1 ≤ n) (hq : 1 ≤ q) (hx : q ≤ Coupled.start n)
    (hc : ¬B.Coprime q) :
    gridResidue n ZwsAudit.theta (B:ZMod q) = 0 := by
  rw [gridResidue,Coupled.central_eq hn]
  refine sum_eq_zero fun p hp => ?_
  by_cases h : (p:ZMod q) = (B:ZMod q)
  · rw [ite_eq_left h,ZwsAudit.theta,ite_eq_right]
    intro hpr
    have h1 := hx.trans_lt (mem_Ioc.mp hp).1
    have hr := hpr.coprime_iff_not_dvd.mpr (fun hh => h1.not_ge (Nat.le_of_dvd hq hh))
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
    exact hc (show B.gcd q = 1 by rw [← he.gcd_eq];exact hr)
  exact ite_eq_right h

theorem theta_table (g : Global) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      TableNear n (Coupled.start n) ZwsAudit.theta (C * apErr n) := by
  obtain ⟨K,hK,hr⟩ := Balance.theta_row g
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 72,logNatTop.eventually (eventually_ge_atTop 8)]
    with n hn hL q hq hx y
  have hw := (Coupled.full n).frame hn hL
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨B,rfl⟩ : ∃ B : ℕ, (B:ZMod q) = y := ⟨y.val,ZMod.natCast_zmod_val _⟩
  have ht : 1 ≤ n := by omega
  rw [stripMain_nat,Coupled.central_eq ht,Nat.card_Ioc,Nat.cast_sub hw.sorted,localMass]
  by_cases hc : B.Coprime q
  · have h1 := hw.sorted.trans hw.ab.2.2
    have hl : 1 ≤ log n := by linarith
    have hh := hr hl (hw.ab.1.trans hw.sorted) hw.ab.2.2 hq (hx.trans h1) hc
    have hi := hr hl hw.ab.1 h1 hq (hx.trans h1) hc
    rw [strip_theta ht,ite_eq_left hc,←div_eq_mul_inv,sub_div,sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add hh hi).trans (le_of_eq (by ring)))
  rw [no_strip ht hq hx hc,ite_eq_right hc,mul_zero,sub_zero,abs_zero]
  unfold apErr
  positivity

#print axioms strip_theta
#print axioms no_strip
#print axioms theta_table

end ZwsAudit.PrimeMark
end
