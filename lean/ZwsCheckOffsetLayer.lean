import ZwsCheckOffsetForce

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Offset
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

/-- Count a composite once for each distinct marked prime for which it is in the
complementary class. Within a single layer the composite is counted only once. -/
def marks (n : ℕ) (U : Finset ℕ) (m : ℕ) := U.filter (fun r => m ∈ extra n r)

def layerSet (n : ℕ) (U : Finset ℕ) (j : ℕ) :=
  (Icc 1 n).filter (fun m => j < (marks n U m).card)

theorem marks_le (hn : 1 < n) (hu : U ⊆ active n) (hm : m ∈ Icc 1 n) :
    (marks n U m).card ≤ 5 := by
  have h1 (r) (h : r ∈ marks n U m) := Cap.in_factors.mp (hu (mem_filter.mp h).1)
  have hp : ∀ r ∈ marks n U m, r.Prime := fun r hr => (h1 r hr).1
  have hd : modulus (marks n U m) ∣ m :=
    (mod_dvd hp).mpr fun _ h => (member.mp (mem_sdiff.mp (mem_filter.mp h).2).1).2.2.1
  obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
  have hi := (Nat.le_of_dvd hm1 hd).trans hm2
  have hl : ((n:ℝ)^(17/100:ℝ))^(marks n U m).card ≤ (n:ℝ) := by
    rw [← prod_const]
    have hx : (∏ r ∈ marks n U m, (r:ℝ)) ≤ n := by
      unfold modulus at hi
      have hv := (Nat.cast_le (α:=ℝ)).mpr hi
      rw [Nat.cast_prod] at hv
      exact hv
    exact (prod_le_prod₀ (by intros;positivity) (fun r h => (h1 r h).2.1.le)).trans hx
  by_contra! hc
  have hn' : (1:ℝ)<n := by exact_mod_cast hn
  have ht := (pow_le_pow_right₀ (Real.one_le_rpow hn'.le (by norm_num : (0:ℝ)≤17/100))
    (by omega : 6 ≤ (marks n U m).card)).trans hl
  rw [← Real.rpow_mul_natCast (by positivity)] at ht
  have hh := Real.rpow_lt_rpow_of_exponent_lt hn'
    (show (1:ℝ) < 17/100 * (6:ℕ) by norm_num)
  rw [Real.rpow_one] at hh
  exact hh.not_ge ht

lemma filter_extra (n r : ℕ) : (Icc 1 n).filter (fun m => m ∈ extra n r) = extra n r :=
  by
    ext m
    rw [mem_filter]
    refine ⟨And.right,fun hm => ⟨?_,hm⟩⟩
    have h := member.mp (mem_sdiff.mp hm).1
    rw [mem_Icc]
    omega

theorem incidence (hn : 1 < n) (hu : U ⊆ active n) (f : ℕ → ℝ) :
    ∑ r ∈ U, ∑ m ∈ extra n r, f m = ∑ j ∈ range 5, ∑ m ∈ layerSet n U j, f m := by
  have h1 (r : ℕ) :
      ∑ m ∈ extra n r, f m = ∑ m ∈ Icc 1 n, if m ∈ extra n r then f m else 0 := by
    rw [← sum_filter,filter_extra]
  simp_rw [h1]
  unfold layerSet
  simp only [sum_filter]
  rw [sum_comm (s:=U),sum_comm (s:=range 5)]
  apply sum_congr rfl
  intro m hm
  rw [← sum_filter,← sum_filter]
  have he : (range 5).filter (fun j => j < (marks n U m).card) = range (marks n U m).card := by
    ext j
    have hh := marks_le hn hu hm
    rw [mem_filter,mem_range,mem_range];omega
  rw [he,sum_const,sum_const,card_range]
  rfl

theorem no_repeats (hn : 1 < n) (hu : U ⊆ active n) :
    ∑ r ∈ U, shortfall n r = ∑ j ∈ range 5, -signed n (layerSet n U j) := by
  unfold shortfall signed
  rw [sum_neg_distrib,sum_neg_distrib,← mul_sum,← mul_sum,incidence hn hu]

theorem one_layer (hn : 1 < n) (hu : U ⊆ active n)
    (hh : T < ∑ r ∈ U, shortfall n r) :
    ∃ j < 5, T/5 < -signed n (layerSet n U j) := by
  rw [no_repeats hn hu] at hh
  by_contra! h
  have hg := sum_le_sum (fun j (hj : j ∈ range 5) => h j (mem_range.mp hj))
  rw [sum_const,card_range,nsmul_eq_mul] at hg
  norm_num at hg
  rw [sum_neg_distrib] at hh
  linarith only [hh,hg]

#print axioms marks_le
#print axioms incidence
#print axioms no_repeats
#print axioms one_layer

end ZwsAudit.Offset
end
