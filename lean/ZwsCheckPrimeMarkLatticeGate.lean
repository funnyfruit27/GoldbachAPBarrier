import ZwsCheckPrimeMarkDuoGain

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

local notation "τ" => Rougher.tau

lemma omega_tau (hp : 0 < p) : (2:ℝ)^num p ≤ τ p := by
  have hi : Set.InjOn modulus p.primeFactors.powerset := by
    intro U hU V hV hh
    exact mod_inj (fun _ h => Nat.prime_of_mem_primeFactors (mem_powerset.mp hU h))
      (fun _ h => Nat.prime_of_mem_primeFactors (mem_powerset.mp hV h)) hh
  have hs : p.primeFactors.powerset.image modulus ⊆ p.divisors := by
    intro d hd
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hd
    have hh := prod_dvd_prod_of_subset U p.primeFactors (fun q : ℕ => q) (mem_powerset.mp hU)
    exact Nat.mem_divisors.mpr ⟨dvd_trans hh (Nat.prod_primeFactors_dvd p),hp.ne'⟩
  have h1 := card_le_card hs
  rw [card_image_of_injOn hi,card_powerset] at h1
  unfold Rougher.tau num
  exact_mod_cast h1

lemma low_small (hp : 0 < p) (z : ℕ) : lowCount z p ≤ num p := by
  refine card_le_card ?_
  intro q hq
  obtain ⟨h,hd⟩ := mem_filter.mp hq
  exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp h).2,hd,hp.ne'⟩

lemma low_vanish (z p : ℕ) : lowCount z p = 0 ↔ beyond z p := by
  rw [lowCount,card_eq_zero,eq_empty_iff_forall_notMem]
  constructor
  · intro h q hq hd
    exact lt_of_not_ge fun hu => h q (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hu,hq⟩,hd⟩)
  intro h q hq
  obtain ⟨ha,hd⟩ := mem_filter.mp hq
  obtain ⟨hu,hp⟩ := Nat.mem_primesLE.mp ha
  exact (h q hp hd).not_ge hu

lemma binomial_small (hp : 0 < p) (ht : num p ≤ h) (z : ℕ) :
    survivor h z p = if beyond z p then 1 else 0 := by
  split
  · rename_i hx
    rw [survivor_formula,ite_eq_left ((low_vanish z p).mpr hx)]
  rename_i hx
  have hh : lowCount z p ≠ 0 := fun ha => hx ((low_vanish z p).mp ha)
  exact (survivor_zero ..).mpr ⟨Nat.pos_of_ne_zero hh,(low_small hp _).trans ht⟩

lemma stencil_cap {u : ℕ → ℝ} (hp : 0 < p)
    (hu : ∀ d ∈ Icc 1 D, |u d| ≤ C) (hc : 0 ≤ C) :
    |stencil D u p| ≤ C * τ p := by
  rw [stencil_apply hp,mul_comm C,Rougher.tau,← nsmul_eq_mul,← sum_const]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd => ?_)
  split
  · rename_i h
    exact hu _ (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,h⟩)
  rwa [abs_zero]

lemma binomial_cap (hp : 0 < p) (hy : 1 ≤ y) (h : ℕ) : |survivor h y p| ≤ τ p := by
  rw [← binomial_apply hy (le_rfl : y^h ≤ y^h)]
  simpa using stencil_cap hp (binomial_ok h y (y^h)).2 zero_le_one

#print axioms omega_tau
#print axioms low_small
#print axioms low_vanish
#print axioms binomial_small
#print axioms stencil_cap
#print axioms binomial_cap

end ZwsAudit.PrimeMark
end
