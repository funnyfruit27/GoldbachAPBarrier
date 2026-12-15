import ZwsCheckPrimeMarkBandTest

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

/-- Symmetric in the factors within each of the two bands. Only singleton,
    pair, and first-band triple tests are used. -/
def sixTerms (a b c d e f : ℝ) (i j : ℕ) :=
  1+a*i+b*j+c*(i.choose 2 : ℝ)+d*i*j+e*(j.choose 2 : ℝ)+f*(i.choose 3 : ℝ)

def bandPolynomial (W : ℕ → ℕ → ℝ) :=
  ∃ a b c d e f, W = sixTerms a b c d e f

lemma optimal_equation {f : ℕ → ℕ → ℝ} (hf : bandPolynomial f) :
    (918:ℝ) = 168*f 0 5 + 4305*f 1 1 - 2030*f 1 2 - 1960*f 2 1 +
      350*f 4 2 + 175*f 5 1 - 90*f 7 0 := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := hf
  norm_num [sixTerms,Nat.choose]
  ring

lemma optimal_lower {f : ℕ → ℕ → ℝ} (hf : bandPolynomial f) (hz : f 1 1 = 0)
    (hr : ∀ i j, 9*i+11*j ≤ 65 → 0 ≤ f i j ∧ f i j ≤ T) : 102/77 ≤ T := by
  linarith only [optimal_equation hf,hz,(hr 0 5 (by decide)).2,(hr 1 2 (by decide)).1,
    (hr 2 1 (by decide)).1,(hr 4 2 (by decide)).2,(hr 5 1 (by decide)).2,
    (hr 7 0 (by decide)).1]

def optimizer := sixTerms (-62/77) (-25/77) (52/77) (10/77) (15/77) (-21/77)

set_option maxHeartbeats 2400000 in
lemma optimal_match (h : 9*i+11*j ≤ 65) : optimizer i j = bandValue i j := by
  have h1 : i ≤ 7 := by omega
  have h2 : j ≤ 5 := by omega
  interval_cases i <;> interval_cases j <;>
    norm_num [optimizer,sixTerms,bandValue,bandNumerator,altZ,Nat.choose]

theorem optimal_certificate (T : ℝ) :
    (∃ f, bandPolynomial f ∧ f 1 1 = 0 ∧
      ∀ i j, 9*i+11*j ≤ 65 → 0 ≤ f i j ∧ f i j ≤ T) ↔ 102/77 ≤ T := by
  constructor
  · rintro ⟨_,hf,hz,hr⟩
    exact optimal_lower hf hz hr
  intro ht
  refine ⟨optimizer,⟨_,_,_,_,_,_,rfl⟩,?_,?_⟩
  · rw [optimal_match (by decide),band_zeros (by decide)]
    exact .inl ⟨rfl,.inl rfl⟩
  intro i j h
  rw [optimal_match h]
  exact ⟨(band_range h).1,(band_range h).2.trans ht⟩

#print axioms optimal_equation
#print axioms optimal_lower
#print axioms optimal_match
#print axioms optimal_certificate

end ZwsAudit.PrimeMark
end
