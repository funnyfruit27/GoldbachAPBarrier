import ZwsCheckRougherChoose

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Rougher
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
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

structure Colors (f : ℕ → ℝ) : Prop where
  unit : f 1 = 1
  small : ∀ d, |f d| ≤ 1

variable {f : ℕ → ℝ}

def mask (M Q : ℕ) (f : ℕ → ℝ) (d : ℕ) :=
  if d ∣ M ∧ d^2 ≤ Q then Tune.raw d f else 0

lemma Colors.raw_size (hf : Colors f) (d : ℕ) : |Tune.raw d f| ≤ tau d := by
  unfold Tune.raw
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ d.divisors, (1:ℝ) := by
      refine sum_le_sum fun e _ => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le _)).trans (hf.small _)
    _ = _ := by simp [tau]

lemma Colors.rules (hf : Colors f) (M : ℕ) (hq : 1 ≤ Q) : Rules Q (mask M Q f) := by
  refine ⟨by simp [mask,Tune.raw,hf.unit,hq],?_⟩
  let S := (Icc 1 Q).filter (fun d => d ∣ M ∧ d^2 ≤ Q)
  have hs : S ⊆ Icc 1 (Nat.sqrt Q) := by
    intro d hd
    obtain ⟨hx,_,hy⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp hx).1,Nat.le_sqrt.mpr (by simpa [sq] using hy)⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  calc
    _ = ∑ d ∈ S, |Tune.raw d f| := by
      unfold S
      rw [sum_filter]
      exact sum_congr rfl fun d _ => by unfold mask;split <;> simp
    _ ≤ ∑ _ ∈ S, (Nat.sqrt Q:ℝ) := by
      exact sum_le_sum fun d hd => (hf.raw_size d).trans (Nat.cast_le.mpr
        ((Nat.card_divisors_le_self d).trans (mem_Icc.mp (hs hd)).2))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right _ hc).trans (Nat.le_sqrt.mp (le_refl (Nat.sqrt Q)))

lemma reconstruct (f : ℕ → ℝ) (hm : 1 ≤ m) (M : ℕ) :
    f (m.gcd M) = ∑ d ∈ m.divisors, if d ∣ M then Tune.raw d f else 0 := by
  have hg := Nat.gcd_pos_of_pos_left M hm
  have hh : (m.divisors.filter fun d => d ∣ M) = (m.gcd M).divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,hg.ne'⟩,fun h => ⟨⟨h.1.1,by omega⟩,h.1.2⟩⟩
  rw [← sum_filter,hh]
  exact ((invert (f:=fun d => Tune.raw d f) (g:=f)).mpr (fun _ _ => rfl) _ hg).symm

#print axioms Colors.rules
#print axioms reconstruct

end ZwsAudit.Rougher
end
