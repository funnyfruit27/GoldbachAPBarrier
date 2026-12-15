import ZwsCheckPrimeMarkGridNodes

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

/-- One real-valued observable at one allowed modulus. -/
structure GridRead (Q : ℕ) where
  d : ℕ
  hd : 0 < d
  hq : d ≤ Q
  test : ZMod d → ℝ

def GridRead.val (b : GridRead Q) (x : ℕ) : ℝ := b.test (x:ZMod b.d)

def frequencyRead (Q : ℕ) (i : Fin (gridRank Q)) (c : ℂ) : GridRead Q where
  d := orderOf (gridNode Q i)
  hd := (grid_order Q i).1
  hq := (grid_order Q i).2
  test z := (c * gridNode Q i ^ z.val).re

lemma frequency_value (Q : ℕ) (i : Fin (gridRank Q)) (c : ℂ) (p : ℕ) :
    (frequencyRead Q i c).val p = (c * gridNode Q i ^ p).re := by
  change (c * gridNode Q i ^ (p:ZMod (orderOf (gridNode Q i))).val).re = _
  rw [ZMod.val_natCast,pow_mod_orderOf]

lemma grid_complex (Q a : ℕ) (f : ℕ → ℝ) :
    ∃ c : Fin (gridRank Q) → ℂ, ∀ p ∈ Ico a (a+gridRank Q),
      ∑ i, c i * gridNode Q i ^ p = (f p:ℂ) := by
  have hi : IsUnit (Matrix.vandermonde (gridNode Q)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr (grid_inj Q)))
  obtain ⟨b,hb⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hi
    (fun j : Fin (gridRank Q) => (f (a+j.val):ℂ))
  refine ⟨fun i => b i / gridNode Q i ^ a,?_⟩
  intro p hp
  obtain ⟨h1,h2⟩ := mem_Ico.mp hp
  let j : Fin (gridRank Q) := ⟨p-a,by omega⟩
  have hj : p = a+j.val := by dsimp [j];omega
  have ht := congrFun hb j
  simp only [Matrix.vecMul,dotProduct,Matrix.vandermonde_apply] at ht
  rw [hj]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) ht
  rw [pow_add,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (grid_nonzero Q i))]

def FitsGrid (n Q : ℕ) (f : ℕ → ℝ) :=
  ∃ b : Fin (gridRank Q) → GridRead Q, ∀ p ∈ central n, ∑ i, (b i).val p = f p

theorem fits_interval (hn : 1 ≤ n)
    (hq : Coupled.stop n - Coupled.start n ≤ gridRank Q) (f : ℕ → ℝ) :
    FitsGrid n Q f := by
  obtain ⟨c,hc⟩ := grid_complex Q (Coupled.start n + 1) f
  refine ⟨fun i => frequencyRead Q i (c i),?_⟩
  intro p hp
  rw [Coupled.central_eq hn,mem_Ioc] at hp
  have hh := congrArg Complex.re (hc p (mem_Ico.mpr (by omega)))
  simpa only [frequency_value,Complex.re_sum,Complex.ofReal_re] using hh

/-- The square-root table interpolates arbitrary data on the actual central interval. -/
theorem fits_sqrt (hn : 40000 ≤ n) (f : ℕ → ℝ) : FitsGrid n (powerAt n (1/2)) f :=
  fits_interval (by omega) (grid_fits hn) f

#print axioms frequency_value
#print axioms grid_complex
#print axioms fits_interval
#print axioms fits_sqrt

end ZwsAudit.PrimeMark
end
