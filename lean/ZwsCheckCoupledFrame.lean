import ZwsCheckQuintMain

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Coupled
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center
open ZwsAudit.Quint
open LixiangAnalyticNumberTheory.PrimeDistribution
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

structure Frame (n a b : ℕ) : Prop where
  large : 16 ≤ n
  high : 8 ≤ log n
  lower : n ≤ 3*a
  sorted : a ≤ b
  upper : b ≤ n-2

lemma Frame.ab (hw : Frame n a b) : 2 ≤ a ∧ a ≤ b ∧ b ≤ n := by
  have := hw.large
  have := hw.lower
  exact ⟨by omega, hw.sorted,hw.upper.trans (Nat.sub_le _ _)⟩

lemma Frame.root (hw : Frame n a b) : √(n:ℝ) ≤ a := by
  have hn : (16:ℝ) ≤ n := by exact_mod_cast hw.large
  have ha : (n:ℝ) ≤ 3 * a := by exact_mod_cast hw.lower
  exact sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩

theorem expand_ap (hw : Frame n a b) (q : ℕ) :
    AP n (samples a b) logWeight q = thetaAP b q n - thetaAP a q n := by
  let T (j : ℕ) := (Ioc 0 j).filter fun p => p.Prime ∧ p ≡ n [MOD q]
  have h : T a ⊆ T b := by
    intro p hp
    obtain ⟨hu,hv⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hu).1,(mem_Ioc.mp hu).2.trans hw.sorted⟩, hv⟩
  have hs : (samples a b).filter (fun p => q ∣ n - p) = T b \ T a := by
    ext p
    rw [Finset.mem_sdiff]
    simp only [samples, T, mem_filter, mem_Ioc]
    have hh : b ≤ n := hw.ab.2.2
    by_cases hp : p ≤ b
    · rw [← Nat.modEq_iff_dvd' (hp.trans hh)]
      constructor
      · rintro ⟨⟨⟨hp1,hp2⟩,hpr⟩,hc⟩
        exact ⟨⟨⟨by omega,hp2⟩,hpr,hc⟩,fun h => hp1.not_ge h.1.2⟩
      · rintro ⟨⟨⟨h0,h1⟩,h2,h3⟩,hn⟩
        exact ⟨⟨⟨lt_of_not_ge fun ht => hn ⟨⟨h0,ht⟩,h2,h3⟩, h1⟩,h2⟩,h3⟩
    · simp [hp]
  rw [AP,hs, sum_sdiff_eq_sub h, thetaAP_eq_sum_Ioc,thetaAP_eq_sum_Ioc,
    Nat.floor_natCast,Nat.floor_natCast]
  rfl

theorem outside_ap {w : ℕ → ℝ} (hw : Frame n a b) (hx : q ≤ a) (hc : ¬n.Coprime q) (hq : 1 ≤ q) :
    AP n (samples a b) w q = 0 := by
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨hu,hv⟩ := mem_filter.mp hp
  obtain ⟨ht,hpr⟩ := mem_filter.mp hu
  have had := mem_Ioc.mp ht
  have he := (Nat.modEq_iff_dvd' (had.2.trans hw.ab.2.2)).mpr hv
  have hqp : q < p := hx.trans_lt had.1
  have he' := hpr.coprime_iff_not_dvd.mpr (fun hd => hqp.not_ge (Nat.le_of_dvd hq hd))
  exact (hc (show n.gcd q = 1 by rw [← he.gcd_eq]; exact he')).elim

theorem aprime (h : Global) : ∃ K : ℝ, 0 < K ∧ ∀ {n a b : ℕ}, Frame n a b →
    GoodRows n a b (K*apErr n) := by
  obtain ⟨K,hK,hr⟩ := theta_row h
  refine ⟨2*K,by positivity,?_⟩
  intro n a b hw j hl hu q hq hx
  have hw' : Frame n a j := ⟨hw.large,hw.high,hw.lower,hl,hu.trans hw.upper⟩
  by_cases hc : n.Coprime q
  · have hlog : 1 ≤ Real.log n := by linarith [hw.high]
    have ha := hw.sorted.trans hw.ab.2.2
    have hj := hr hlog (hw.ab.1.trans hl) (hu.trans hw.ab.2.2) hq (hx.trans ha) hc
    have hi := hr hlog hw.ab.1 ha hq (hx.trans ha) hc
    rw [expand_ap hw',localMass,ite_eq_left hc,expected,← div_eq_mul_inv,sub_div,
      sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add hj hi).trans (le_of_eq (by ring)))
  rw [outside_ap hw' hx hc hq,localMass,ite_eq_right hc,mul_zero,sub_zero,abs_zero]
  unfold apErr
  positivity

#print axioms Frame.root
#print axioms aprime

end ZwsAudit.Coupled
end
