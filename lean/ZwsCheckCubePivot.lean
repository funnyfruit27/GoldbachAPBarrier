import ZwsCheckCubeSetup

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

lemma step (j : ℕ) : period j = 2 * period (j+1) := by
  unfold period ampl
  rw [pow_succ]
  field_simp

lemma end_level (hn : 2 ≤ n) (m : ℕ) : tiny n m (n+1) = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨hq,h⟩ := mem_filter.mp hq
  have hp := (Nat.prime_of_mem_primeFactors hq).two_le
  have h1 : (n:ℝ) < ampl n := by unfold ampl;exact_mod_cast n.lt_two_pow_self
  have h2 := log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0<n) : 0 < (n:ℝ))
  have h3 : (1:ℝ)/2 < log q := lt_of_lt_of_le
    (by linarith only [Real.log_two_gt_d9] : 1/2 < log 2)
    (Real.log_le_log (by norm_num) (by exact_mod_cast hp))
  have h4 := (div_lt_iff₀ (Real.log_pos (by exact_mod_cast hn : 1 < (n:ℝ)))).mp h
  have h5 := mul_lt_mul_of_pos_left h4 (ampl_pos (n+1))
  rw [← mul_assoc,product_period,one_mul] at h5
  rw [show ampl (n+1) = ampl n * 2 from pow_succ _ _] at h5
  linarith only [h1,h2,h5,mul_lt_mul_of_pos_left h3 (ampl_pos n)]

structure Chosen (n m j : ℕ) (U : Finset ℕ) : Prop where
  sub : U ⊆ m.primeFactors
  count : U.card ≤ 3
  max : j = 0 ∨ U.card = 3
  cover : tiny n m j ⊆ U
  low : ∀ q ∈ U, coordinate n q ≤ 2 * period j

lemma pivot (hn : 2 ≤ n) (m : ℕ) :
    ∃ j ∈ range (n+2), ∃ U : Finset ℕ, Chosen n m j U := by
  let ok := fun j => (tiny n m j).card ≤ 2
  have hh : ok (n+1) := by simp [ok,end_level hn m]
  have hx : ∃ j, ok j := ⟨n+1,hh⟩
  let j := Nat.find hx
  have he : ok j := Nat.find_spec hx
  have hj : j ≤ n+1 := Nat.find_min' hx hh
  have hv : ∀ i < j, ¬ok i := fun _ h => Nat.find_min hx h
  refine ⟨j,mem_range.mpr (by omega),?_⟩
  generalize h : j = v at he hv ⊢
  unfold ok at he hv
  cases v with
  | zero =>
    exact ⟨tiny n m 0,filter_subset _ _,by omega,Or.inl rfl,Subset.rfl,fun _ hq =>
      (mem_filter.mp hq).2.le.trans (by linarith only [period_pos 0])⟩
  | succ i =>
    have h2 : tiny n m (i+1) ⊆ tiny n m i := by
      intro q hq
      obtain ⟨hq,hx'⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨hq,hx'.trans_le ?_⟩
      rw [step i]
      linarith only [period_pos (i+1)]
    obtain ⟨V,hc,hv',hk⟩ := exists_subsuperset_card_eq h2 (he.trans (by decide : 2≤3))
      (lt_of_not_ge (hv i (Nat.lt_succ_self i)))
    exact ⟨V,hv'.trans (filter_subset _ _),hk.le,Or.inr hk,hc,fun _ hq =>
      (mem_filter.mp (hv' hq)).2.le.trans_eq (step i)⟩

#print axioms step
#print axioms end_level
#print axioms pivot

end ZwsAudit.Cube
end
