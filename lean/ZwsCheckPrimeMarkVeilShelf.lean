import ZwsCheckPrimeMarkVeilBands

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

lemma ring_sum (α : ℝ) (ht : θ < 1) (m : ℕ) :
    (∑ i ∈ range m, ringLayer α θ (i+1)) = α*θ/(1-θ)*(1-θ^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := (sub_pos.mpr ht).ne'
    rw [sum_range_succ,ih,ringLayer,pow_succ]
    field_simp
    ring

lemma ring_choice (hb : 0 ≤ β) (ha : β < α) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧ ∃ m : ℕ, β < ∑ i ∈ range m, ringLayer α θ (i+1) := by
  have hp : 0 < α+β := by linarith
  obtain ⟨θ,ht,hu⟩ := exists_between (show β/(α+β)<1/2 by
    rw [div_lt_iff₀ hp]
    linarith)
  have hv : 0 < θ := lt_of_le_of_lt (div_nonneg hb hp.le) ht
  have h1 : θ < 1 := by linarith
  have h2 : β < α*θ/(1-θ) := by
    rw [lt_div_iff₀ (sub_pos.mpr h1)]
    rw [div_lt_iff₀ hp] at ht
    linarith only [ht]
  have hh := (tendsto_const_nhds (x:=α*θ/(1-θ))).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one hv.le h1))
  rw [sub_zero,mul_one] at hh
  obtain ⟨m,hm⟩ := (hh.eventually (lt_mem_nhds h2)).exists
  exact ⟨θ,hv,hu,m,by rw [ring_sum α h1];exact hm⟩

theorem shelf_all (hn : 2 ≤ n) (ha : 0 < α) (ht' : 0 < θ) (hv' : θ < 1)
    (hb : β < ∑ i ∈ range m, ringLayer α θ (i+1))
    (hd : 1 ≤ d) (ht : d ≤ powerAt n β) : ShelfTest n α θ m d := by
  by_contra hh
  unfold ShelfTest at hh
  push Not at hh
  choose! f hf hf' using hh
  have hsub : (range m).image f ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(ringBand_prime (hf i hi)).1,hf' i hi,by omega⟩
  have hinj : Set.InjOn f ↑(range m) := by
    intro i hi j hj he
    have h0 := hf i hi
    rw [he] at h0
    exact ringBand_unique (by omega) ha ht' hv' h0 (hf j hj)
  have hx := Sieve.log_dvd hd hsub
  rw [sum_image hinj] at hx
  have hs : (∑ i ∈ range m, ringLayer α θ (i+1))*log n ≤ log d := by
    rw [sum_mul]
    refine (sum_le_sum ?_).trans hx
    intro i hi
    have hu := (ringBand_prime (hf i hi)).2.1
    have hv := Real.log_le_log (by positivity : 0 < (n:ℝ)^(ringLayer α θ (i+1))) hu.le
    rwa [Real.log_rpow (by positivity)] at hv
  have hv : (d:ℝ) ≤ (n:ℝ)^β := (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
  have hz := Real.log_le_log (by positivity) hv
  rw [Real.log_rpow (by positivity)] at hz
  exact (mul_lt_mul_of_pos_right hb (Real.log_pos (by exact_mod_cast (by omega : 1 < n) :
    (1:ℝ)<n))).not_ge (hs.trans hz)

#print axioms ring_sum
#print axioms ring_choice
#print axioms shelf_all

end ZwsAudit.PrimeMark
end
