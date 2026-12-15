import ZwsCheckPrimeMarkVeilCRT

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

variable [NeZero M]

def ringFace (n : ℕ) (U : Finset ℕ) (both : Bool) (x : ZMod M) :=
  vTable both (Sieve.base U) (Sieve.density (localMass n) U)
    (rawClean U x) (rawClean U ((n:ZMod M)-x))

lemma ringFace_project [NeZero d] (hd : d ∣ M) (hc : ∀ q ∈ U, q ∣ d)
    (n : ℕ) (both : Bool) (x : ZMod M) :
    ringFace n U both x = ringFace n U both (ZMod.castHom hd (ZMod d) x) := by
  unfold ringFace
  rw [raw_project hd hc x,raw_project hd hc ((n:ZMod M)-x),map_sub,map_natCast]

lemma rawClean_choices (U : Finset ℕ) (x : ZMod M) : rawClean U x = 0 ∨ rawClean U x = 1 := by
  rw [rawClean,Sieve.mass_flag]
  split <;> simp

lemma ringFace_bound (h : StableOdds (Sieve.base U) (Sieve.density (localMass n) U))
    (both : Bool) (x : ZMod M) : |ringFace n U both x| ≤ 1 :=
  vTable_bounds h both (rawClean_choices _ _) (rawClean_choices _ _)

lemma ringFace_full (n : ℕ) (M : ℕ) [NeZero M] (both : Bool) (x : ZMod M) :
    ringFace n M.primeFactors both x =
      vTable both (unitFraction M) (reducibleDensity n M)
        (unitFlag x) (unitFlag ((n:ZMod M)-x)) := by
  have hm := NeZero.pos M
  rw [ringFace,unit_flag_formula,unit_flag_formula,unitFraction,Balance.totient_formula,
    mul_div_cancel_left₀ _ (by positivity)]
  rfl

lemma ringFace_zero [NeZero d] (hd : d ∣ M) (hs : U ⊆ M.primeFactors)
    (hc : ∀ p ∈ U, ¬ p ∣ d) (h : StableOdds (Sieve.base U) (Sieve.density (localMass n) U))
    (both : Bool) (f : ZMod d → ℝ) :
    (∑ x : ZMod M, f (ZMod.castHom hd (ZMod d) x) * ringFace n U both x) = 0 := by
  have hp (q) (hq : q ∈ U) := Nat.prime_of_mem_primeFactors (hs hq)
  have hv : modulus U ∣ M := (mod_dvd hp).mpr fun _ hq => Nat.dvd_of_mem_primeFactors (hs hq)
  let _ : NeZero (modulus U) := ⟨(mod_pos hp).ne'⟩
  have hf : (modulus U).primeFactors = U := Nat.primeFactors_prod hp
  have h1 : StableOdds (unitFraction (modulus U)) (reducibleDensity n (modulus U)) := by
    rw [unitFraction,Balance.totient_formula,mul_div_cancel_left₀ _
      (by exact_mod_cast (mod_pos hp).ne' : (modulus U:ℝ) ≠ 0),reducibleDensity,hf]
    exact h
  have h2 : Nat.Coprime d (modulus U) := Nat.coprime_prod_right_iff.mpr fun p hx =>
    Nat.coprime_comm.mp ((hp p hx).coprime_iff_not_dvd.mpr (hc p hx))
  have h3 := raw_split hd hv h2 f (ringFace n U both)
  have hi : (∑ x : ZMod (modulus U), ringFace n U both x) = 0 := by
    refine Eq.trans (sum_congr rfl ?_) (vTable_zeros h1 both)
    intro x _
    have hy := ringFace_full n (modulus U) both x
    rw [hf] at hy
    exact hy
  rw [hi,zero_div,mul_zero] at h3
  have hm := NeZero.pos M
  rw [div_eq_zero_iff] at h3
  have hh := h3.resolve_right (by positivity)
  refine Eq.trans (sum_congr rfl fun x _ => ?_) hh
  rw [ringFace_project hv (fun q hq => dvd_prod_of_mem (fun p => p) hq)]

#print axioms ringFace_project
#print axioms rawClean_choices
#print axioms ringFace_bound
#print axioms ringFace_full
#print axioms ringFace_zero

end ZwsAudit.PrimeMark
end
