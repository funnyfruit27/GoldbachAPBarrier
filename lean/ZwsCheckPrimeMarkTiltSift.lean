import ZwsCheckPrimeMarkTiltCRT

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

def unitProbe (hd : d ∣ M) (f : ZMod d → ℝ) (u : (ZMod M)ˣ) :=
  f (ZMod.castHom hd (ZMod d) (u:ZMod M))

def twinVal (n : ℕ) (u : (ZMod M)ˣ) := ((n:ZMod M)-(u:ZMod M)).val

variable [NeZero M] [NeZero d]

lemma split_flag (hd : d ∣ M) [NeZero e] (he : e ∣ M) (hc : Nat.Coprime d e)
    (n : ℕ) (f : ZMod d → ℝ) :
    (∑ u, unitProbe hd f u * Sieve.flag (twinVal n u) e) =
      (∑ u, unitProbe hd f u)*localMass n e := by
  have hh := unit_split hd he hc f (fun y => if y = n then 1 else 0)
  rw [unit_atom,← avg_unit_val hd] at hh
  have ht := Nat.totient_pos.mpr (NeZero.pos M)
  simp only [unitProbe,twinVal,flag_residue he]
  rw [div_mul_eq_mul_div] at hh
  exact (div_left_inj₀ (by positivity : (M.totient:ℝ) ≠ 0)).mp hh

lemma split_clean (hd : d ∣ M) (hs : U ⊆ M.primeFactors)
    (hc : ∀ p ∈ U, ¬ p ∣ d) (n : ℕ) (f : ZMod d → ℝ) :
    (∑ u, unitProbe hd f u * Sieve.density (Sieve.flag (twinVal n u)) U) =
      (∑ u, unitProbe hd f u)*Sieve.density (localMass n) U := by
  simp only [full_superset,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun D hD => ?_
  have hS (p) (hp : p ∈ D) := Nat.prime_of_mem_primeFactors (hs (mem_powerset.mp hD hp))
  have he : modulus D ∣ M := (mod_dvd hS).mpr
    (fun _ h => Nat.dvd_of_mem_primeFactors (hs (mem_powerset.mp hD h)))
  let _ : NeZero (modulus D) := ⟨(mod_pos hS).ne'⟩
  have hv : Nat.Coprime d (modulus D) := Nat.coprime_prod_right_iff.mpr fun p hp =>
    Nat.coprime_comm.mp ((hS p hp).coprime_iff_not_dvd.mpr (hc p (mem_powerset.mp hD hp)))
  simp only [flag_mod _ hS,mass_product _ hS]
  simp_rw [mul_left_comm (unitProbe hd f _) ((-1:ℝ)^D.card),← mul_sum,split_flag hd he hv]
  ring

#print axioms split_flag
#print axioms split_clean

end ZwsAudit.PrimeMark
end
