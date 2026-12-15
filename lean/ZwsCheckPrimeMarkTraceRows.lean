import ZwsCheckPrimeMarkTraceCost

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

lemma trace_left_bound (hc : 0 ≤ C) (hr : GoodRows n a b C)
    (hQ : Q ≤ a) (ha : a ≤ j) (hb : j ≤ b) :
    |∑ p ∈ Ioc a j, leftDiff n Q p| ≤ 16*Q*C := by
  simp_rw [left_exact]
  rw [block_swap Q (Ioc a j) (fun p d => Quint.residual n d p)]
  refine trace_bound hc fun d hd => ?_
  rw [Quint.first_rows ha]
  exact hr j ha hb d (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans hQ)

theorem trace_pair_bound (ha : a ≤ b) (hb : b ≤ n) (X Y : ℕ) :
    |∑ p ∈ Ioc a b, pairDiff n X Y p| ≤ 512*X*Y := by
  simp_rw [pair_exact]
  rw [block_swap X (Ioc a b) (fun p e => block Y (fun d => Coupled.delta n e d p))]
  rw [show (512:ℝ)*X*Y = 16*X*(16*Y*2) by ring]
  refine trace_bound (by positivity) (fun e he => ?_)
  rw [block_swap Y (Ioc a b) (fun p d => Coupled.delta n e d p)]
  exact trace_bound (by norm_num) fun _ hd =>
    crt_count (mem_Icc.mp he).1 (mem_Icc.mp hd).1 ha hb

lemma trace_tail_count (hm : 1 ≤ m) (hx : 1 ≤ X) :
    (m.divisors.filter (X < ·)).card ≤ m/X := by
  let s := m.divisors.filter (X < ·)
  have he (d) (hd : d ∈ s) : m/(m/d) = d := by
    have hv := (mem_filter.mp hd).1
    have hp := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hv))
      (Nat.pos_of_mem_divisors hv)
    calc
      _ = (d*(m/d))/(m/d) := congrArg (· / (m/d)) (Nat.mul_div_cancel'
        (Nat.dvd_of_mem_divisors hv)).symm
      _ = d := Nat.mul_div_cancel _ hp
  have hi : Set.InjOn (m / ·) ↑s := fun i hi j hj h =>
    (he i hi).symm.trans ((congrArg (m / ·) h).trans (he j hj))
  have hs : s.image (m / ·) ⊆ Icc 1 (m/X) := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    obtain ⟨hv,hp⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hv))
      (Nat.pos_of_mem_divisors hv),Nat.div_le_div_left hp.le hx⟩
  simpa [card_image_of_injOn hi] using card_le_card hs

lemma trace_tail (hm : 1 ≤ m) (hx : 1 ≤ X) (B : ℕ) :
    |localMass B m - partialLocal B m X| ≤ 1/(X:ℝ) := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < m)
  rw [←Nat.abs_cast (R:=ℝ) m,←abs_mul,truncated_identity hm]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply (sum_le_sum (s:=m.divisors.filter (X < ·)) (fun d _ => local_unit B d)).trans
  rw [sum_const,nsmul_eq_mul,mul_one,Nat.abs_cast,←mul_div_assoc,mul_one]
  exact (Nat.cast_le.mpr (trace_tail_count hm hx)).trans Nat.cast_div_le

#print axioms trace_left_bound
#print axioms trace_pair_bound
#print axioms trace_tail_count
#print axioms trace_tail

end ZwsAudit.PrimeMark
end
