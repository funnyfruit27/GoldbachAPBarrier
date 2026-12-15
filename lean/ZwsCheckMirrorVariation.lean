import ZwsCheckMirrorScore

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Mirror
open ZwsAudit.Windows ZwsAudit.Arc
variable {n m i j k p q d X Y M A B C D R : ℕ} {x y t H ε V : ℝ} {f g : ℕ → ℂ}

theorem jump_bar (n m j : ℕ) (i : Fin m) (z : ℂ) :
    ‖jump (bar n m i z) j‖ ≤ (if j=first n m i then ‖z‖ else 0) +
      (if j=last n m i then ‖z‖ else 0) := by
  by_cases a : j ∈ bin n m i
  · rw [jump,bar,ite_eq_left a,bar]
    by_cases b : j+1 ∈ bin n m i
    · rw [ite_eq_left b,sub_self,norm_zero]
      split_ifs <;> positivity
    · have h : j=last n m i := by
        simp only [bin,mem_Ioc] at a b
        omega
      rw [ite_eq_right b,sub_zero,ite_eq_left h]
      split <;> simp
  rw [jump,bar,ite_eq_right a,bar]
  by_cases b : j+1 ∈ bin n m i
  · have h : j=first n m i := by
      simp only [bin,mem_Ioc] at a b
      omega
    rw [ite_eq_left b,zero_sub,norm_neg,ite_eq_left h]
    split <;> simp
  · rw [ite_eq_right b,sub_self,norm_zero]
    split_ifs <;> positivity

theorem variation_bar (n m : ℕ) (i : Fin m) (z : ℂ) :
    variation n (bar n m i z) ≤ 2*‖z‖ := by
  refine (sum_le_sum (s:=range n) fun j _ => jump_bar n m j i z).trans ?_
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq']
  split_ifs <;> linarith [norm_nonneg z]

theorem variation_packet (n m : ℕ) (z : Fin m → ℂ) :
    variation n (packet n m z)^2 ≤ 4 * m * strength m z := by
  have h : variation n (packet n m z) ≤ 2*∑ i, ‖z i‖ := by
    calc
      _ ≤ ∑ j ∈ range n, ∑ i, ‖jump (bar n m i (z i)) j‖ := by
        refine sum_le_sum fun j _ => ?_
        simp only [jump,packet,←sum_sub_distrib]
        exact norm_sum_le ..
      _ = ∑ i, variation n (bar n m i (z i)) := by rw [sum_comm];rfl
      _ ≤ ∑ i, 2*‖z i‖ := sum_le_sum fun _ _ => variation_bar ..
      _ = _ := by rw [mul_sum]
  have a := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m)) (fun _ => (1:ℝ)) (fun i => ‖z i‖)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at a
  refine (pow_le_pow_left₀ (variation_nn ..) h 2).trans ?_
  unfold strength
  linarith only [a]

theorem tame_packet (l : 64 ≤ Real.log n) (a : 1 ≤ m) (b : 16*m ≤ n)
    (s : (m:ℝ) ≤ Real.log n ^ C) (z : Fin m → ℂ) :
    tame n (2*C+1) (packet n m z) := by
  have k := strength_nn m z
  have g : (n:ℝ) ≤ 16*m * (width n m:ℝ) := by exact_mod_cast width_est a b
  have t := Real.log_natCast_nonneg n
  have v : 64 * (m:ℝ)^2 ≤ Real.log n ^ (2*C+1) := by
    rw [pow_succ (Real.log n),mul_comm 2 C,pow_mul,mul_comm (64:ℝ)]
    gcongr
  unfold tame
  rw [power_packet]
  calc
    _ ≤ (4 * m * strength m z) * (16*m * (width n m:ℝ)) :=
      mul_le_mul (variation_packet ..) g (by positivity) (by positivity)
    _ = 64 * (m:ℝ)^2 * (strength m z * width n m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right v (by positivity)

#print axioms variation_packet
#print axioms tame_packet

end ZwsAudit.Mirror
end
