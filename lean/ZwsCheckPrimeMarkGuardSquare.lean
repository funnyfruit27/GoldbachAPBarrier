import ZwsCheckPrimeMarkGuardTest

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

def beam (n M R k : ℕ) :=
  ∑ U ∈ guardFamily M.primeFactors R, guardMode n U k

def beamHeight (n M R : ℕ) :=
  guardHeight M.primeFactors (localMass n) R

variable [NeZero M] {𝒟 : ℕ → Prop} {a : ZMod M → ℝ}

lemma beam_full {x : ZMod M} (hx : IsUnit x) (n R : ℕ) :
    beam n M R x.val = beamHeight n M R :=
  sum_congr rfl fun _ hu => guardMode_unit (mem_powerset.mp (mem_filter.mp hu).1) hx n

lemma beam_floor (ev : Even n) (hr : 1 ≤ R) (M : ℕ) : 1 ≤ beamHeight n M R :=
  height_one (local_sane ev (fun _ hp => Nat.prime_of_mem_primeFactors hp)) hr

theorem beam_energy (ev : Even n) (h : Tracks 𝒟 L a)
    (ht : ∀ d, 1 ≤ d → d ≤ R*R → 𝒟 d) :
    (∑ u : (ZMod M)ˣ, (1-a u)*(beam n M R (twinVal n u))^2) =
      (1-(L*unitFraction M)⁻¹)*(M.totient:ℝ)*beamHeight n M R := by
  let F := guardFamily M.primeFactors R
  have hs (U) (hU : U ∈ F) := mem_powerset.mp (mem_filter.mp hU).1
  have hi (U) (hU : U ∈ F) :
      (∑ u : (ZMod M)ˣ, ∑ V ∈ F, (1-a u)*
        (guardMode n U (twinVal n u)*guardMode n V (twinVal n u))) =
        (1-(L*unitFraction M)⁻¹)*(M.totient:ℝ)*guardOdds (localMass n) U := by
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun V hV => (mode_meter n h ht hU hV).trans
      (congrArg (fun t : ℝ => (1-(L*unitFraction M)⁻¹)*t) (mode_ortho ev (hs U hU) (hs V hV)))) ?_
    simp only [mul_ite,mul_zero,sum_ite_eq,ite_eq_left hU,mul_assoc]
  simp only [beam,sq,sum_mul_sum]
  simp only [mul_sum,beamHeight,guardHeight]
  rw [sum_comm]
  exact sum_congr rfl hi

#print axioms beam_full
#print axioms beam_floor
#print axioms beam_energy

end ZwsAudit.PrimeMark
end
