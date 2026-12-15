import ZwsCheckPrimeMarkReserve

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

lemma prime_large (hp : Nat.Prime p) (hz : z < p) : beyond z p := by
  intro q hq hd
  rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd]

lemma full_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      (n:ℝ) * centralMass n ≤ C * capacityAt n := by
  obtain ⟨C,hC,h⟩ := clipped_cost
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop 4096,cut_ge_nat 6 4] with n hn hz ev
  let f : ℕ → Prop := fun p => Nat.Prime p ∧ Nat.Prime (n-p)
  let S := (Ioc (start n) (stop n)).filter f
  have hs : 4 * cut n 6 ≤ n := by
    refine (Nat.mul_le_mul_right (cut n 6) hz).trans ?_
    rw [← sq]
    exact (Nat.pow_le_pow_right (by omega : 1 ≤ cut n 6) (by decide : 2 ≤ (2:ℕ)^6)).trans
      (brackets n 6).1
  have hh : ∀ p ∈ S, Twins.both n (cut n 6) p := by
    intro p hp
    obtain ⟨hm,h1,h2⟩ := mem_filter.mp hp
    have hx := mem_Ioc.mp hm
    unfold start stop at hx
    exact ⟨h1.pos,by omega,prime_large h1 (by omega),prime_large h2 (by omega)⟩
  have ht := h (by omega) ev le_rfl hz S hh (fun p hp => Or.inl (hh p hp))
  refine le_trans ?_ ht
  rw [← total_pair (by omega : 1 ≤ n),half_character,← nsmul_eq_mul,← sum_const]
  unfold S
  rw [sum_filter]
  refine sum_le_sum fun p hp => ?_
  have hu := mem_Ioc.mp hp
  unfold stop at hu
  by_cases h1 : Nat.Prime p
  · by_cases h2 : Nat.Prime (n-p)
    · rw [ite_eq_left (show f p from ⟨h1,h2⟩),pairValue,theta,theta,
        ite_eq_left h1,ite_eq_left h2,sq]
      exact mul_le_mul (log_order (by omega : p ≤ n)) (log_order (Nat.sub_le n p))
        (log_nn _) (log_nn _)
    simp [pairValue,theta,h2]
  simp [pairValue,theta,h1]

lemma min_square (hy : 65536 ≤ cut n 6) (hp : p ∈ harvest n i) :
    num p ≤ 2 := by
  obtain ⟨r,hr,ht⟩ := mem_biUnion.mp hp
  obtain ⟨hpr,_,_,_,hb⟩ := grower_scale (j:=6) hy le_rfl hr
  obtain ⟨s,hs,_,rfl⟩ := (crop_info hpr hb ht).2.2
  have he : (r*s).primeFactors ⊆ {r,s} := by
    intro q hq
    obtain ⟨h,h1,_⟩ := Nat.mem_primeFactors.mp hq
    simp only [mem_insert,mem_singleton]
    rcases h.dvd_mul.mp h1 with hh|hh
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq h hpr).mp hh)
    exact Or.inr ((Nat.prime_dvd_prime_iff_eq h hs).mp hh)
  exact (card_le_card he).trans (card_le_two ..)

#print axioms prime_large
#print axioms full_upper
#print axioms min_square

end ZwsAudit.PrimeMark
end
