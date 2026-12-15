import ZwsCheckPrimeMarkTiltMain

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

lemma probe_lift (hd : d ∣ M) (hs : U ⊆ M.primeFactors) (hc : ∀ p ∈ U, ¬ p ∣ d) :
    ∃ e, d ∣ e ∧ e ∣ M ∧ (∀ p ∈ U, ¬ p ∣ e) ∧ ∀ p ∈ M.primeFactors \ U, p ∣ e := by
  let V := M.primeFactors \ U
  have hv (q) (hq : q ∈ V) := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
  have he : modulus V ∣ M := (mod_dvd hv).mpr
    (fun _ h => Nat.dvd_of_mem_primeFactors (mem_sdiff.mp h).1)
  refine ⟨d.lcm (modulus V),Nat.dvd_lcm_left ..,Nat.lcm_dvd hd he,?_,?_⟩
  · intro p hp hz
    have hh := Nat.prime_of_mem_primeFactors (hs hp)
    have hy := hh.dvd_mul.mp (hz.trans (Nat.lcm_dvd_mul ..))
    have hx := Nat.mem_primeFactors.mpr ⟨hh,hy.resolve_left (hc p hp),(mod_pos hv).ne'⟩
    rw [modulus,Nat.primeFactors_prod hv] at hx
    exact (mem_sdiff.mp hx).2 hp
  intro p hp
  exact (dvd_prod_of_mem (fun q => q) hp).trans (Nat.dvd_lcm_right ..)

def pulse (n : ℕ) (U : Finset ℕ) (t : ℕ) :=
  (Sieve.density (Sieve.flag t) U - Sieve.density (localMass n) U) /
    (1-Sieve.density (localMass n) U)

lemma pulse_project [NeZero M] [NeZero e] (he : e ∣ M) (hc : ∀ q ∈ U, q ∣ e)
    (n : ℕ) (x : ZMod M) :
    pulse n U ((n:ZMod M)-x).val =
      pulse n U ((n:ZMod e) - ZMod.castHom he (ZMod e) x).val := by
  have hd : Sieve.density (Sieve.flag ((n:ZMod M)-x).val) U =
      Sieve.density (Sieve.flag ((n:ZMod e) - ZMod.castHom he (ZMod e) x).val) U := by
    refine prod_congr rfl fun q hq => ?_
    rw [flag_residue ((hc q hq).trans he),flag_residue (hc q hq),cast_reduce]
  rw [pulse,pulse,hd]

lemma pulse_zero [NeZero M] [NeZero d] (hd : d ∣ M) (hs : U ⊆ M.primeFactors)
    (hc : ∀ p ∈ U, ¬ p ∣ d) (n : ℕ) (f : ZMod d → ℝ) :
    (∑ u, unitProbe hd f u * pulse n U (twinVal n u)) = 0 := by
  simp only [pulse,← mul_div_assoc,mul_sub,← sum_div,sum_sub_distrib,← sum_mul,
    split_clean hd hs hc,sub_self,zero_div]

#print axioms probe_lift
#print axioms pulse_project
#print axioms pulse_zero

end ZwsAudit.PrimeMark
end
