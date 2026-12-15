import ZwsCheckCoupledMixed
import ZwsCheckZeroCount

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

def rate (n e d : ℕ) : ℝ :=
  if e.gcd d ∣ n then ((e.lcm d:ℕ):ℝ)⁻¹ else 0

def pairMask (n e d p : ℕ) : ℝ := if e ∣ n-p ∧ d ∣ p then 1 else 0

def delta (n e d p : ℕ) := pairMask n e d p - rate n e d

lemma crt_count (he : 1 ≤ e) (hd : 1 ≤ d) (ha : a ≤ b) (hb : b ≤ n) :
    |∑ p ∈ Ioc a b, delta n e d p| ≤ 2 := by
  simp only [delta,pairMask,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    mul_one,Nat.card_Ioc,Nat.cast_sub ha]
  rw [rate]
  by_cases hg : e.gcd d ∣ n
  · obtain ⟨r,hr,hr'⟩ := Nat.chineseRemainder' (Nat.modEq_zero_iff_dvd.mpr hg)
    have h : ((Ioc a b).filter fun p => e ∣ n-p ∧ d ∣ p) =
        (Ioc a b).filter fun p => p ≡ r [MOD e.lcm d] := by
      refine filter_congr fun p hp => ?_
      have h1 : p ≤ n := (mem_Ioc.mp hp).2.trans hb
      rw [← Nat.modEq_and_modEq_iff_modEq_lcm,← Nat.modEq_iff_dvd' h1,
        ← Nat.modEq_zero_iff_dvd]
      exact and_congr ⟨fun hx => hx.trans hr.symm,fun hx => hx.trans hr⟩
        ⟨fun hx => hx.trans hr'.symm,fun hx => hx.trans hr'⟩
    rw [h,ite_eq_left hg,← div_eq_mul_inv]
    exact Zero.count_interval (Nat.lcm_pos he hd) ha r
  have h : ((Ioc a b).filter fun p => e ∣ n-p ∧ d ∣ p) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hu,h1,h2⟩ := mem_filter.mp hp
    have hp' := (mem_Ioc.mp hu).2.trans hb
    have hh := dvd_add (dvd_trans (Nat.gcd_dvd_left e d) h1)
      (dvd_trans (Nat.gcd_dvd_right e d) h2)
    exact hg (by rwa [Nat.sub_add_cancel hp'] at hh)
  rw [h,ite_eq_right hg]
  norm_num

#print axioms crt_count

end ZwsAudit.Coupled
end
