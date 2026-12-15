import ZwsCheckCapPresift

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Offset
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero
open scoped Topology

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

theorem local_ratio (hn : 0 < n) (hp : p.Prime) :
    1-localMass n p ≤ (1-(p:ℝ)⁻¹) * twin p *
      (if p ∈ factors n then corr p else 1) * (if p = 2 then 2 else 1) := by
  rw [mass_prime n hp]
  by_cases he : p = 2
  · subst p
    simp only [factors,mem_filter,lt_self_iff_false,and_false,ite_false,ite_true]
    split <;> norm_num [twin]
  have h2 : 2 < p := by have := hp.two_le; omega
  have h3 : (2:ℝ)<p := by exact_mod_cast h2
  have h4 : 0 < (p:ℝ)-1 := by linarith
  have h5 : 0 < (p:ℝ)-2 := by linarith
  have h6 : 0 < (p:ℝ) := by linarith
  simp only [twin,hp,h2,and_self,ite_true,ite_eq_right he,mul_one]
  by_cases hd : p ∣ n
  · have hf : p ∈ factors n := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩,h2⟩
    rw [ite_eq_left hd,ite_eq_left hf,corr]
    apply le_of_eq
    field_simp
    ring
  have hf : p ∉ factors n := fun h => hd (corr_spec h).2.1
  rw [ite_eq_right hd,ite_eq_right hf,mul_one]
  apply le_of_eq
  field_simp
  ring

theorem density_ratio (hn : 0 < n) (ev : Even n) (hP : ∀ p ∈ U, Nat.Prime p)
    (hc : Cap.closeProduct U ε) :
    Sieve.density (localMass n) U ≤ (1+ε) * (base U * sigma n) := by
  have ht : 0 ≤ ∏ p ∈ U, twin p := prod_nonneg fun _ _ => (twin_bounds _).1
  have ha : 0 ≤ truncCorr n U := prod_nonneg fun p hp =>
    zero_le_one.trans (corr_spec (mem_inter.mp hp).2).2.2.2
  have hb := base_nonnegative hP
  have hd : (∏ p ∈ U, if p = 2 then (2:ℝ) else 1) ≤ 2 := by
    rw [prod_ite_eq' U 2 (fun _ => (2:ℝ))]
    split <;> norm_num
  have hI : U ∩ factors n = U.filter (· ∈ factors n) := by ext; simp
  refine (prod_le_prod₀ (s:=U) (f:=fun p => 1 - localMass n p)
    (fun p hp => sub_nonneg.mpr ((mass_bounds ev (hP p hp)).2.1.trans (by norm_num)))
    (fun p hp => local_ratio hn (hP p hp))).trans ?_
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,← prod_filter,← hI]
  have hle : truncCorr n U ≤ ∏ p ∈ factors n, corr p :=
    prod_le_prod_of_subset_of_one_le₀ inter_subset_right
      (fun _ h => zero_le_one.trans (corr_spec (mem_inter.mp h).2).2.2.2)
      (fun _ h _ => (corr_spec h).2.2.2)
  have hf := Hinge.factor_nonneg n
  refine (mul_le_mul_of_nonneg_left hd (mul_nonneg (mul_nonneg hb ht) ha)).trans ?_
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show (∏ p ∈ U, twin p) ≤ (1+ε)*∏' p : ℕ, twin p from hc) hf) hb
  have h1 := mul_le_mul_of_nonneg_left hle (mul_nonneg hb ht)
  simp only [sigma,factors,corr,truncCorr,Hinge.localFactor,base] at h1 hh ⊢
  linarith only [h1,hh]

theorem ratio_ready (he : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, Cap.closeProduct (Sieve.head z) ε := by
  obtain ⟨V,hV,h⟩ := Cap.select_primes he
  filter_upwards [eventually_ge_atTop (↑(V.sup id):ℝ)] with z hz
  have hu : V ⊆ Sieve.head z := fun p hp => (mem_head ((Nat.cast_nonneg _).trans hz)).mpr
    ⟨(Nat.cast_le.mpr (le_sup (f:=id) hp)).trans hz,hV p hp⟩
  exact (prod_le_prod_of_subset_of_le_one₀ hu (fun p _ => (twin_bounds p).1)
    (fun p _ _ => (twin_bounds p).2)).trans h

#print axioms local_ratio
#print axioms density_ratio
#print axioms ratio_ready

end ZwsAudit.Offset
end
