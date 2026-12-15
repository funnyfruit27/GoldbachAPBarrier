import ZwsCheckSieveRelative

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Sieve
open SpectralChen.Wave
variable {n m i j h r p q d X Y M A B C D R : ℕ} {x y t H ε δ V : ℝ} {f g : ℕ → ℂ}

variable {a b : ℕ} {u v K : ℝ} {P : Finset ℕ}

def radius (n m : ℕ) (u : ℝ) := Real.log n ^ (u / (4*(m:ℝ)+6))

theorem radius_pos (hl : 1 < Real.log n) (m : ℕ) (hu : 0 < u) :
    1 < radius n m u :=
  Real.one_lt_rpow hl (by positivity)

theorem radius_level (hl : 0 < Real.log n) (m : ℕ) (u : ℝ) :
    level (Real.log (radius n m u)) m = Real.log n ^ u := by
  unfold level radius
  rw [Real.log_rpow hl, Real.rpow_def_of_pos hl]
  congr 1
  field_simp

theorem radius_le (hl : 1 ≤ Real.log n) (m : ℕ) (hu : u ≤ 1) :
    radius n m u ≤ Real.log n := by
  unfold radius
  conv_rhs => rw [← Real.rpow_one (Real.log n)]
  exact Real.rpow_le_rpow_of_exponent_le hl
    ((div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) m]))

theorem prime_head_cutoff (hy : 0 < y) (hP : P ⊆ head y) :
    ∀ p ∈ P, Nat.Prime p ∧ ltSum p ≤ Real.log y := by
  intro p hp
  obtain ⟨hx,ht⟩ := (mem_head hy.le).mp (hP hp)
  exact ⟨ht, Real.log_le_log (by exact_mod_cast ht.pos) hx⟩

theorem screened (H : SmallAP) (hu : 0 < u) (hv : 0 ≤ v)
    (huv : u+v < gain) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → ∀ {a b : ℕ}, Window n a b → LongEnough n a b v →
    ∀ m : ℕ, budget m ≤ 1/2 → ∀ P ⊆ head (radius n m u), ∀ t : ℝ, |t| ≤ 1 →
    |sift n (samples a b) P (bias n t) - model n a b P| ≤
      (2*budget m + ε) * model n a b P := by
  obtain ⟨K,hK,h⟩ := weighted_screen H
  have hu' : u ≤ 1 := by unfold gain at huv; linarith
  filter_upwards [h, reserve huv hK hε] with n hn hres
  intro he a b hw hl m hm P hP t ht
  have h1 : 1 < Real.log n := by linarith [hw.high]
  have hz := radius_pos h1 m hu
  have hx := Real.log_pos hz
  have hd := radius_level (zero_lt_one.trans h1) m u
  have hf : level (Real.log (radius n m u)) m ≤ Real.log n := by
    rw [hd]
    conv_rhs => rw [← Real.rpow_one (Real.log n)]
    exact Real.rpow_le_rpow_of_exponent_le h1.le hu'
  have hs : P ⊆ head (Real.log n) := hP.trans (Nat.primesLE_mono
    (Nat.floor_mono (radius_le h1.le m hu')))
  have ht' := hn he hw m hm _ hx hf P
    (prime_head_cutoff (zero_lt_one.trans hz) hP) t ht
  rw [hd] at ht'
  rw [add_mul]
  exact ht'.trans (add_le_add_right (hres he hw hl P hs) _)

#print axioms radius_level
#print axioms radius_le
#print axioms screened

end ZwsAudit.Sieve
end
