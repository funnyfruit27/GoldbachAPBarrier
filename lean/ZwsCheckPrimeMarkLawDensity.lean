import ZwsCheckPrimeMarkLawFlag
import ZwsCheckPrimeMarkLawPush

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

def unitFlag (x : ZMod M) : ℝ := if IsUnit x then 1 else 0
def reducibleDensity (n M : ℕ) := Sieve.density (localMass n) M.primeFactors
def pairFactor (n M : ℕ) := reducibleDensity n M / unitFraction M

lemma full_superset (f : ℕ → ℝ) (P : Finset ℕ) :
    Sieve.density f P = ∑ D ∈ P.powerset, (-1:ℝ)^D.card * ∏ p ∈ D, f p := by
  have hh := prod_one_add (f:=fun p => (-1:ℝ)*f p) P
  simp only [prod_mul_distrib,prod_const] at hh
  simpa only [neg_one_mul,← sub_eq_add_neg,Sieve.density] using hh

lemma unit_flag_formula (x : ZMod M) :
    unitFlag x = Sieve.density (Sieve.flag x.val) M.primeFactors := by
  simp only [unitFlag,Sieve.mass_flag,isUnit_survival]

lemma unit_overlap (n M : ℕ) [NeZero M] :
    (∑ u : (ZMod M)ˣ, unitFlag ((n:ZMod M)-(u:ZMod M)))/(M.totient:ℝ) = reducibleDensity n M := by
  simp only [unit_flag_formula,reducibleDensity,full_superset]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun D hD => ?_
  have hS (p) (hp : p ∈ D) := Nat.prime_of_mem_primeFactors (mem_powerset.mp hD hp)
  have hd : modulus D ∣ M := (mod_dvd hS).mpr
    (fun _ h => Nat.dvd_of_mem_primeFactors (mem_powerset.mp hD h))
  let _ : NeZero (modulus D) := ⟨(mod_pos hS).ne'⟩
  simp only [flag_mod _ hS,mass_product _ hS,← mul_sum,mul_div_assoc,flag_average hd]

lemma joint_flags (n M : ℕ) [NeZero M] :
    (∑ x : ZMod M, unitFlag x * unitFlag ((n:ZMod M)-x))/(M:ℝ) =
      unitFraction M * reducibleDensity n M := by
  have hm := NeZero.pos M
  have ht := Nat.totient_pos.mpr hm
  have hh (x : ZMod M) : unitFlag x * unitFlag ((n:ZMod M)-x) =
      if IsUnit x then unitFlag ((n:ZMod M)-x) else 0 := by
    unfold unitFlag
    split <;> ring
  simp only [hh]
  rw [sum_unit_only (fun x => unitFlag ((n:ZMod M)-x)),← unit_overlap,unitFraction]
  field_simp

omit [NeZero M] in
lemma factor_pos (he : Even n) (hm : 0 < M) : 0 < pairFactor n M :=
  div_pos (Sieve.density_pos he (fun _ h => Nat.prime_of_mem_primeFactors h)) (fraction_pos hm)

#print axioms full_superset
#print axioms unit_flag_formula
#print axioms unit_overlap
#print axioms joint_flags
#print axioms factor_pos

end ZwsAudit.PrimeMark
end
