import ZwsCheckMarkedCRT

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Marked
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding income band correction quarter envelope profile levelSum standard
open scoped Topology
open ZwsAudit.Hinge hiding band rest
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def rawSum (n a b Q e d : ℕ) :=
  ∑ p ∈ Ioc a b, divides e p * divides d (n-p) * baseValue n Q p

theorem raw_bound (h : Ready n Q C T) (hw : Frame n a b) (he : 1 < e) (hd : 1 ≤ d)
    (hQ : e * d ≤ Q) :
    |rawSum n a b Q e d| ≤ jointCost n Q := by
  have hg : 1 ≤ e.lcm d := Nat.lcm_pos (by omega) hd
  have hs : e.lcm d ≤ Q := (Nat.le_of_dvd (Nat.mul_pos (by omega) hd)
    (Nat.lcm_dvd_mul e d)).trans hQ
  by_cases hv : ∃ t ∈ Ioc a b, e ∣ t ∧ d ∣ n-t
  · obtain ⟨t,ht,h1,h2⟩ := hv
    let B := t + e.lcm d * n
    have hb : n ≤ B := le_trans (Nat.le_mul_of_pos_left n hg) (Nat.le_add_left _ _)
    have hh : e.lcm d ∣ B-t := by rw [show B-t=e.lcm d * n by unfold B;omega];exact dvd_mul_right _ _
    have heB : e ∣ B := dvd_add h1 (dvd_mul_of_dvd_left (Nat.dvd_lcm_left _ _) n)
    have hdn : B ≡ n [MOD d] := by
      have hte : t ≡ B [MOD d] := (Nat.modEq_iff_dvd' (by unfold B;omega : t ≤ B)).mpr
        (dvd_trans (Nat.dvd_lcm_right _ _) hh)
      exact hte.symm.trans ((Nat.modEq_iff_dvd' ((mem_Ioc.mp ht).2.trans hw.ab.2.2)).mpr h2)
    have hnc : ¬B.Coprime (e.lcm d) := by
      intro hc
      have hu : e ∣ 1 := hc.gcd_eq_one ▸ Nat.dvd_gcd heB (Nat.dvd_lcm_left _ _)
      exact he.not_ge (Nat.le_of_dvd (by decide) hu)
    have ht' := counted h hw hb hg hs hnc b hw.sorted le_rfl
    refine (le_of_eq ?_).trans ht'
    exact congrArg abs (sum_congr rfl fun p hp => by
      simp only [general_crt ((mem_Ioc.mp hp).2.trans hw.ab.2.2) hb heB hdn])
  have hu : rawSum n a b Q e d = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have hx : ¬(e ∣ p ∧ d ∣ n-p) := fun hx => hv ⟨p,hp,hx⟩
    unfold divides
    split_ifs <;> simp_all
  rw [hu,abs_zero]
  exact joint_nn _ _

#print axioms raw_bound

end ZwsAudit.Marked
end
