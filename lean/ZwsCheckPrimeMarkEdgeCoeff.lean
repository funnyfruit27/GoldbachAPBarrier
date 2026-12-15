import ZwsCheckPrimeMarkBandLoss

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

/-- Coefficient of the divisibility indicator after reordering the Ramanujan sum. -/
def atomCoef (X d : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 X, if d ∈ q.divisors then Tune.weight q d else 0

lemma factor_stencil (hu : X ≤ D) (p : ℕ) :
    Tune.factor X p = stencil D (atomCoef X) p := by
  rw [stencil]
  simp only [atomCoef,sum_mul]
  rw [sum_comm,Tune.factor,Tune.block]
  refine sum_congr rfl fun q hq => ?_
  have hh := (Zero.div_range hq).trans (Icc_subset_Icc_right hu)
  rw [← sum_subset hh (f:=fun d => (if d ∈ q.divisors then Tune.weight q d else 0) *
    divides d p) (fun d _ hd => by simp [hd])]
  exact sum_congr rfl fun d hd => by rw [ite_eq_left hd];rfl

lemma atom_unit (X : ℕ) : atomCoef X 1 = Tune.levelSum X := by
  refine sum_congr rfl fun q hq => ?_
  have h1 : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,Nat.ne_of_gt (mem_Icc.mp hq).1⟩
  simp [h1,Tune.weight,Zero.mob1]

lemma atom_bound (hn : 1 ≤ n) (hx : X ≤ n) (hd : d ∈ Icc 1 n) :
    |atomCoef X d| ≤ 2 * envelope n ^ 2 := by
  let f (q : ℕ) := Zero.coeff q * d
  have h0 (q : ℕ) : 0 ≤ f q := mul_nonneg (Zero.coeff_nonneg _) (Nat.cast_nonneg d)
  have ht : (Icc 1 X).filter (fun q => d ∈ q.divisors) ⊆ (Icc 1 n).image (d * ·) := by
    intro q hq
    obtain ⟨hq,hd'⟩ := mem_filter.mp hq
    have hv := Nat.dvd_of_mem_divisors hd'
    obtain ⟨hl,hr⟩ := mem_Icc.mp hq
    exact mem_image.mpr ⟨q/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hv)
      (mem_Icc.mp hd).1,(Nat.div_le_self ..).trans (hr.trans hx)⟩,Nat.mul_div_cancel' hv⟩
  rw [atomCoef,← sum_filter]
  calc
    _ ≤ ∑ q ∈ (Icc 1 X).filter (fun q => d ∈ q.divisors), f q := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun q _ => ?_)
      rw [Tune.weight,abs_mul,abs_of_nonneg (Zero.coeff_nonneg _),abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Nat.cast_nonneg _) (Zero.mob_le _))
        (Zero.coeff_nonneg _)
    _ ≤ ∑ q ∈ (Icc 1 n).image (d * ·), f q :=
      sum_le_sum_of_subset_of_nonneg ht fun q _ _ => h0 q
    _ ≤ 2 * envelope n ^ 2 := by
      rw [sum_image (show Set.InjOn (d * ·) (Icc 1 n) from
        fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left (mem_Icc.mp hd).1 hh)]
      refine (sum_le_sum (fun j hj => factor_cost hn hd hj)).trans ?_
      rw [← mul_sum]
      refine (mul_le_mul (env_squared hn)
        ((Balance.inverse_sum hn le_rfl).trans (env_big n)) (by positivity)
        (mul_nonneg (by norm_num) (env_nn _))).trans_eq ?_
      ring

#print axioms factor_stencil
#print axioms atom_unit
#print axioms atom_bound

end ZwsAudit.PrimeMark
end
