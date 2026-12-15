import ZwsCheckPivotRay

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Pivot
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve hiding factors model kept
open ZwsAudit.Zero hiding line model
open ZwsAudit.Balance hiding plain income band correction quarter envelope profile levelSum standard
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
open ZwsAudit.Rougher hiding tally
open ZwsAudit.Marked
open LixiangAnalyticNumberTheory.SieveMethods
open ZwsAudit.Twins
open ZwsAudit.Strip
open ZwsAudit.Sweep hiding complete
open MeasureTheory
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def gcdForm (f : ℕ → ℝ) (Q : ℕ) :=
  ∑ d ∈ Icc 1 Q, ∑ e ∈ Icc 1 Q, f d * f e / (d.lcm e:ℝ)

lemma intersection (hd : d ∈ Icc 1 Q) (he : e ∈ Icc 1 Q) :
    (Icc 1 Q).filter (fun a => a ∣ d ∧ a ∣ e) = (d.gcd e).divisors := by
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
  have hh := Nat.gcd_pos_of_pos_left e hd1
  ext a
  rw [mem_filter,mem_Icc,Nat.mem_divisors,Nat.dvd_gcd_iff]
  exact ⟨fun h => ⟨h.2,hh.ne'⟩,fun h =>
    ⟨⟨Nat.pos_of_dvd_of_pos h.1.2 (mem_Icc.mp he).1,(Nat.le_of_dvd hd1 h.1.1).trans hd2⟩,h.1⟩⟩

lemma single_kernel (f : ℕ → ℝ) (hd : d ∈ Icc 1 Q) (he : e ∈ Icc 1 Q) :
    f d * f e / (d.lcm e:ℝ) =
      ∑ a ∈ Icc 1 Q, (a.totient:ℝ) * (ray f a d * ray f a e) := by
  have h1 : (d:ℝ) > 0 := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1)
  have h2 : (e:ℝ) > 0 := by exact_mod_cast (show 0 < e from (mem_Icc.mp he).1)
  have h3 : (d.lcm e:ℝ) > 0 := by
    exact_mod_cast Nat.lcm_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1
  have h4 : (d.gcd e:ℝ)*(d.lcm e:ℝ) = d * (e:ℝ) := by exact_mod_cast Nat.gcd_mul_lcm d e
  calc
    _ = (d.gcd e:ℝ) * (f d/d * (f e/e)) := by
      field_simp
      linear_combination -f d * f e * h4
    _ = _ := by
      have hp : (d.gcd e:ℝ) =
          ∑ a ∈ (Icc 1 Q).filter (fun a => a ∣ d ∧ a ∣ e), (a.totient:ℝ) := by
        rw [intersection hd he,← Nat.cast_sum,Nat.sum_totient]
      rw [hp,sum_mul,sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : a ∣ d <;> by_cases hb : a ∣ e <;> simp [ray,ha,hb]

#print axioms single_kernel

end ZwsAudit.Pivot
end
