import ZwsCheckPrimeMarkTiltOne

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

variable [NeZero M] [NeZero d]

lemma split_one (hd : d ∣ M) (hs : U ⊆ M.primeFactors)
    (hp : p ∈ U) (hp' : p ∣ d) (hc : ∀ q ∈ U.erase p, ¬ q ∣ d)
    (n : ℕ) (f : ZMod d → ℝ) :
    (∑ u, unitProbe hd f u * oneCoat n (twinVal n u) U) =
      (∑ u, unitProbe hd f u)*Sieve.density (localMass n) U := by
  let b (x : ZMod d) : ℝ := if ZMod.castHom hp' (ZMod p) x = n then 1 else 0
  let g (x : ZMod d) := f x * (1-b x)
  let j (x : ZMod d) := f x * (b x-localMass n p)
  have h1 (u : (ZMod M)ˣ) :
      unitProbe hd f u * oneCoat n (twinVal n u) U =
      unitProbe hd g u * oneCoat n (twinVal n u) (U.erase p) +
      unitProbe hd j u * Sieve.density (Sieve.flag (twinVal n u)) (U.erase p) := by
    have hh := coat_insert n (twinVal n u) (notMem_erase p U)
    rw [insert_erase hp] at hh
    rw [hh]
    simp only [unitProbe,j,g,b,twinVal,cast_reduce,flag_residue (hp'.trans hd)]
    ring
  have h2 (u : (ZMod M)ˣ) :
      unitProbe hd g u + unitProbe hd j u = unitProbe hd f u * (1-localMass n p) := by
    simp only [unitProbe,g,j]
    ring
  have he := (erase_subset p U).trans hs
  simp only [h1,sum_add_distrib,split_coat hd he hc,split_clean hd he hc]
  rw [← add_mul,← sum_add_distrib]
  simp only [h2,← sum_mul,mul_assoc,density_drop _ hp]

def TouchOne (d : ℕ) (U : Finset ℕ) : Prop :=
  ∀ p ∈ U, p ∣ d → ∀ q ∈ U, q ∣ d → p = q

theorem tilt_preserve (hd : d ∣ M) (hs : U ⊆ M.primeFactors)
    (hc : TouchOne d U) (n : ℕ) (f : ZMod d → ℝ) :
    (∑ u, unitProbe hd f u * oneCoat n (twinVal n u) U) =
      (∑ u, unitProbe hd f u)*Sieve.density (localMass n) U := by
  by_cases h : ∀ p ∈ U, ¬ p ∣ d
  · exact split_coat hd hs h n f
  push Not at h
  obtain ⟨p,hp,hpd⟩ := h
  exact split_one hd hs hp hpd (fun q hq hqd => (mem_erase.mp hq).1
    (hc q (mem_erase.mp hq).2 hqd p hp hpd)) n f

#print axioms split_one
#print axioms tilt_preserve

end ZwsAudit.PrimeMark
end
