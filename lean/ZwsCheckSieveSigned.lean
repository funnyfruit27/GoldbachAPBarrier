import ZwsCheckSieveUnsigned

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ}

def shifted (n p : ℕ) : ℝ := ArithmeticFunction.liouville (n-p)
def initial (n y q r : ℕ) :=
  ((range (n-1)).filter Nat.Prime).filter fun p => p ≤ y ∧ p % q = r
def SmallAP : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    ∀ y q r : ℕ, y ≤ N-2 → 1 ≤ q → (q:ℝ) ≤ Real.log N → r < q →
      |∑ p ∈ initial N y q r, shifted N p| ≤ K*N/(Real.log N)^(1+1/1280:ℝ)

theorem restrict_signed (hw : Window n a b) (q : ℕ) :
    AP n (samples a b) (shifted n) q =
      (∑ p ∈ initial n b q (n%q), shifted n p) -
      ∑ p ∈ initial n a q (n%q), shifted n p := by
  have sub : initial n a q (n%q) ⊆ initial n b q (n%q) := by
    intro p hp
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨h1,h2.trans hw.sorted,h3⟩
  have hs : (samples a b).filter (fun p => q ∣ n-p) =
      initial n b q (n%q) \ initial n a q (n%q) := by
    ext p
    rw [Finset.mem_sdiff]
    simp only [samples,initial,mem_filter,mem_range,mem_Ioc]
    have hh := hw.upper
    have hh' := hw.large
    by_cases hp : p ≤ b
    · rw [← Nat.modEq_iff_dvd' (hp.trans hw.ab.2.2),Nat.ModEq]
      constructor
      · rintro ⟨⟨⟨hp1,hp2⟩,hpr⟩,hc⟩
        exact ⟨⟨⟨by omega,hpr⟩,hp2,hc⟩,fun h => hp1.not_ge h.2.1⟩
      · rintro ⟨⟨⟨h0,h1⟩,h2,h3⟩,hn⟩
        exact ⟨⟨⟨lt_of_not_ge fun ht => hn ⟨⟨h0,h1⟩,ht,h3⟩, h2⟩,h1⟩,h3⟩
    · simp [hp]
  rw [AP,hs,sum_sdiff_eq_sub sub]

theorem signed_ap (H : SmallAP) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Window n a b →
    ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ Real.log n →
    |AP n (samples a b) (shifted n) q| ≤ K * scale n := by
  obtain ⟨K,hK,N,_,h⟩ := H
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro he a b hw q hq hx
  have hv := Nat.mod_lt n hq
  have hu := h n hn he a q _ (hw.sorted.trans hw.upper) hq hx hv
  have ht := h n hn he b q _ hw.upper hq hx hv
  rw [restrict_signed hw]
  refine (abs_sub _ _).trans ((add_le_add ht hu).trans ?_)
  unfold scale gain
  exact le_of_eq (by ring)

theorem shifted_abs (hw : Window n a b) (hp : p ∈ samples a b) : |shifted n p| = 1 := by
  have hu := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hl := hw.large
  have hv := hw.upper
  have ht : n-p ≠ 0 := by omega
  rw [shifted,ArithmeticFunction.liouville_apply ht,Int.cast_pow,Int.cast_neg,Int.cast_one,
    abs_pow,abs_neg,abs_one,one_pow]

def bias (n : ℕ) (t : ℝ) (p : ℕ) := 1 + t * shifted n p

theorem bias_nonneg (hw : Window n a b) (ht : |t| ≤ 1) (hp : p ∈ samples a b) :
    0 ≤ bias n t p := by
  have h : |t * shifted n p| ≤ 1 := by rw [abs_mul,shifted_abs hw hp,mul_one]; exact ht
  unfold bias
  linarith [(abs_le.mp h).1]

#print axioms restrict_signed
#print axioms signed_ap
#print axioms shifted_abs
#print axioms bias_nonneg

end ZwsAudit.Sieve
end
