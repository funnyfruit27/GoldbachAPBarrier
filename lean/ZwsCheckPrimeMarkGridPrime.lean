import ZwsCheckPrimeMarkVeilBounds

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

/-- An elementary upper bound for the reciprocal squares of the primes. -/
lemma odd_tail_step (i : ℕ) :
    1 / (((2*i+5:ℕ):ℝ)^2) ≤ 1/(4*((i:ℝ)+2)) - 1/(4*(((i+1:ℕ):ℝ)+2)) := by
  push_cast
  field_simp
  nlinarith

lemma odd_tail (Q : ℕ) :
    (∑ p ∈ (range Q).image (fun i => (2*i+5:ℕ)), 1/((p:ℝ)^2)) ≤ 1/8 := by
  have hi : Set.InjOn (fun i : ℕ => 2*i+5) ↑(range Q) := by
    intro a _ b _ h
    dsimp at h
    omega
  rw [sum_image hi]
  let f (i : ℕ) := 1/(4*((i:ℝ)+2))
  calc
    _ ≤ ∑ i ∈ range Q, (f i - f (i+1)) := sum_le_sum fun i _ => odd_tail_step i
    _ = f 0 - f Q := sum_range_sub' f Q
    _ ≤ 1/8 := (sub_le_self _ (by unfold f;positivity)).trans (by norm_num [f])

lemma prime_tail (Q : ℕ) :
    (∑ p ∈ Nat.primesLE Q, 1/((p:ℝ)^2)) ≤ 35/72 := by
  let s := (range Q).image (fun i : ℕ => 2*i+5)
  have hs : Nat.primesLE Q ⊆ insert 2 (insert 3 s) := by
    intro p hp
    obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hp
    have ha := h2.two_le
    rcases h2.eq_two_or_odd with h|h
    · exact mem_insert.mpr (Or.inl h)
    by_cases h3 : p = 3
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl h3)))
    refine mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr ?_)))
    exact mem_image.mpr ⟨(p-5)/2,mem_range.mpr (by omega),by omega⟩
  have hx (a : ℕ) (ha : a < 5) : a ∉ s := by
    intro hh
    obtain ⟨i,_,hi⟩ := mem_image.mp hh
    omega
  have h2 : 2 ∉ insert 3 s := by simp [hx 2 (by decide)]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  rw [sum_insert h2,sum_insert (hx 3 (by decide))]
  have hh : (∑ p ∈ s, 1/((p:ℝ)^2)) ≤ 1/8 := odd_tail Q
  push_cast
  linarith

lemma prime_square_sum (Q : ℕ) :
    72*(∑ p ∈ Nat.primesLE Q, (Q/p)^2) ≤ 35*Q^2 := by
  have hh : (∑ p ∈ Nat.primesLE Q, ((Q/p:ℕ):ℝ)^2) ≤ (Q:ℝ)^2*(35/72) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (prime_tail Q) (sq_nonneg (Q:ℝ)))
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [←mul_div_assoc,mul_one,←div_pow]
    exact pow_le_pow_left₀ (by positivity) Nat.cast_div_le _
  have ha : 72*(∑ p ∈ Nat.primesLE Q, ((Q/p:ℕ):ℝ)^2) ≤ 35*(Q:ℝ)^2 := by linarith
  exact_mod_cast ha

#print axioms odd_tail_step
#print axioms odd_tail
#print axioms prime_tail
#print axioms prime_square_sum

end ZwsAudit.PrimeMark
end
