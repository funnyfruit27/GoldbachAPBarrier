import ZwsCheckStripHarm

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

lemma staircase (hU : Icc 1 X ⊆ U) (f : ℕ → ℕ → ℝ) :
    ∑ q ∈ Icc 1 X, ∑ d ∈ q.divisors, f d (q/d) =
    ∑ d ∈ U, ∑ j ∈ Icc 1 (X/d), f d j := by
  rw [sum_sigma' (σ:=fun _ => ℕ), sum_sigma' (σ:=fun _ => ℕ)]
  let fromPair : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun v => ⟨v.2,v.1/v.2⟩
  let toPair : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun v => ⟨v.1*v.2,v.1⟩
  refine sum_bij' (fun v _ => fromPair v) (fun v _ => toPair v) ?_ ?_ ?_ ?_ (by intros;rfl)
  · rintro ⟨q,d⟩ h
    obtain ⟨hq,hd⟩ := mem_sigma.mp h
    obtain ⟨hq1,hqX⟩ := mem_Icc.mp hq
    have h1 := Nat.pos_of_mem_divisors hd
    have h2 := Nat.le_of_dvd hq1 (Nat.dvd_of_mem_divisors hd)
    exact mem_sigma.mpr ⟨hU (mem_Icc.mpr ⟨h1,h2.trans hqX⟩),
      mem_Icc.mpr ⟨Nat.div_pos h2 h1,Nat.div_le_div_right hqX⟩⟩
  · rintro ⟨d,j⟩ h
    obtain ⟨_,hj⟩ := mem_sigma.mp h
    obtain ⟨hj1,hjX⟩ := mem_Icc.mp hj
    change 1 ≤ j at hj1
    change j ≤ X/d at hjX
    have hd : 0 < d := Nat.pos_of_ne_zero (by
      intro hd
      subst d
      simp at hjX
      omega)
    have h1 : 0 < d*j := Nat.mul_pos hd hj1
    have h2 : d*j ≤ X := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hjX
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨h1,h2⟩,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,h1.ne'⟩⟩
  · rintro ⟨q,d⟩ h
    change (⟨d*(q/d),d⟩ : Σ _ : ℕ, ℕ) = ⟨q,d⟩
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_sigma.mp h).2)]
  · rintro ⟨d,j⟩ h
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_sigma.mp h).2
    change 1 ≤ j at h1
    change j ≤ X/d at h2
    have hd : 0 < d := Nat.pos_of_ne_zero (by
      intro hd
      subst d
      simp at h2
      omega)
    change (⟨d,d*j/d⟩ : Σ _ : ℕ, ℕ) = ⟨d,j⟩
    rw [Nat.mul_div_cancel_left _ hd]

#print axioms staircase

end ZwsAudit.Strip
end
