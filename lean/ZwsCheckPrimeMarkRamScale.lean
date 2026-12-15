import ZwsCheckPrimeMarkRamForm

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

variable {ι : Type}

lemma multiple_test (hd : 0 < d) (t k : ℕ) :
    d ∣ t*k ↔ d / t.gcd d ∣ k := by
  let b := t.gcd d
  have hh : 0 < b := Nat.gcd_pos_of_pos_right t hd
  have h1 : b*(d/b) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right t d)
  have h2 : b*(t/b) = t := Nat.mul_div_cancel' (Nat.gcd_dvd_left t d)
  have hg : (t/b).Coprime (d/b) := Nat.coprime_div_gcd_div_gcd hh
  constructor
  · intro hv
    apply hg.symm.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hh
    rwa [← mul_assoc,h1,h2]
  intro hv
  have hx := mul_dvd_mul (Nat.gcd_dvd_left t d) hv
  rwa [h1] at hx

lemma multiples_error (hd : 0 < d) (t X : ℕ) :
    |(X:ℝ) * ((t.gcd d:ℝ) / d) - ∑ i ∈ Icc 1 X, divides d (t*i)| ≤ 1 := by
  have hg := Nat.gcd_pos_of_pos_right t hd
  have he : 0 < d / t.gcd d :=
    Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right t d)) hg
  have hs : (X:ℝ) * ((t.gcd d:ℝ) / d) = (X:ℝ) / ((d/t.gcd d:ℕ):ℝ) := by
    have hv : (t.gcd d:ℝ) * ((d/t.gcd d:ℕ):ℝ) = d := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right t d)
    rw [eq_div_iff (by positivity),mul_assoc,div_mul_eq_mul_div,hv,div_self (by positivity),mul_one]
  rw [hs]
  simp only [divides,multiple_test hd,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [show ((Icc 1 X).filter (fun x => d/t.gcd d ∣ x)).card = X / (d/t.gcd d) from
    Pivot.multiple_card he X]
  exact Pivot.floor_cost he X

lemma DivForm.first_estimate (P : DivForm ι) (t X : ℕ) {Z : ℝ}
    (hc : ∀ i ∈ P.pool, |P.amp i| ≤ Z) :
    |X * P.first t - ∑ r ∈ Icc 1 X, P.evalAt (t*r)| ≤ P.pool.card * Z := by
  rw [DivForm.first,mul_sum]
  simp only [DivForm.evalAt]
  rw [sum_comm (s:=Icc 1 X),← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sum,show (X:ℝ)*(P.amp i/P.freq i*(t.gcd (P.freq i):ℝ)) =
    P.amp i*(X*((t.gcd (P.freq i):ℝ) / P.freq i)) by ring,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (multiples_error (P.pos i hi) t X)).trans (hc i hi)

#print axioms multiple_test
#print axioms multiples_error
#print axioms DivForm.first_estimate

end ZwsAudit.PrimeMark
end
