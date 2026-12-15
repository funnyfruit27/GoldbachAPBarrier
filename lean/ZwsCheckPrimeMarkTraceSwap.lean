import ZwsCheckPrimeMarkToneMain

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

lemma trace_mults (hd : d ∈ Icc 1 Q) :
    ((Icc 1 Q).filter (fun q => d ∣ q)) = (Icc 1 (Q/d)).image (d * ·) := by
  have hp := (mem_Icc.mp hd).1
  ext q
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hq,hv⟩
    obtain ⟨h1,h2⟩ := mem_Icc.mp hq
    exact ⟨q/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hv) hp,
      Nat.div_le_div_right h2⟩,Nat.mul_div_cancel' hv⟩
  rintro ⟨e,he,rfl⟩
  obtain ⟨h1,h2⟩ := mem_Icc.mp he
  exact ⟨mem_Icc.mpr ⟨Nat.mul_pos hp h1,by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp h2⟩,dvd_mul_right _ _⟩

lemma trace_swap (Q : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, f d (q/d)) =
      ∑ d ∈ Icc 1 Q, ∑ j ∈ Icc 1 (Q/d), f d j := by
  calc
    _ = ∑ q ∈ Icc 1 Q, ∑ d ∈ Icc 1 Q, if d ∣ q then f d (q/d) else 0 := by
      refine sum_congr rfl fun q hq => ?_
      rw [←sum_filter]
      have he : (Icc 1 Q).filter (· ∣ q) = q.divisors := by
        ext d
        rw [mem_filter,Nat.mem_divisors]
        have hh := (mem_Icc.mp hq).1
        exact ⟨fun hd => ⟨hd.2,by omega⟩,fun hd => ⟨Zero.div_range hq
          (Nat.mem_divisors.mpr hd),hd.1⟩⟩
      rw [he]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      have hp := (mem_Icc.mp hd).1
      rw [←sum_filter,trace_mults hd,sum_image (show Set.InjOn (d * ·) ↑(Icc 1 (Q/d))
        from fun _ _ _ _ hh => Nat.eq_of_mul_eq_mul_left hp hh)]
      simp only [Nat.mul_div_cancel_left _ hp]

lemma trace_inv_sq (Q : ℕ) : (∑ d ∈ Icc 1 Q, 1/(d:ℝ)^2) ≤ 2 := by
  suffices hh : (∑ d ∈ Icc 1 Q, 1/(d:ℝ)^2) ≤ 2 - 1/(Q:ℝ) by
    exact hh.trans (sub_le_self _ (by positivity))
  induction Q with
  | zero => norm_num
  | succ Q ih =>
    rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ Q+1),
      sum_insert (by simp)]
    push_cast
    by_cases h : Q = 0
    · subst Q
      norm_num
    have h1 : 1/((Q:ℝ)+1)^2 ≤ 1/(Q:ℝ) - 1/((Q:ℝ)+1) := by
      field_simp
      linarith
    linarith

#print axioms trace_mults
#print axioms trace_swap
#print axioms trace_inv_sq

end ZwsAudit.PrimeMark
end
