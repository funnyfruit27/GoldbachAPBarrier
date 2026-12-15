import ZwsCheckZeroArithmetic

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Zero
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def count (q r n : ℕ) := ((range n).filter fun i => i ≡ r [MOD q]).card

theorem count_limits (hq : 1 ≤ q) (n r : ℕ) :
    n/q ≤ count q r n ∧ count q r n ≤ n/q+1 := by
  let S := (range n).filter fun i => i ≡ r [MOD q]
  let f := fun k => k*q + r%q
  have hf : Function.Injective f := by
    intro x y h
    exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel h)
  have hsub : (range (n/q)).image f ⊆ S := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have h1 := Nat.mul_le_mul_right q (mem_range.mp hk : k+1 ≤ n/q)
    have h2 := Nat.mod_lt r hq
    have h3 := Nat.div_mul_le_self n q
    rw [Nat.succ_mul] at h1
    refine mem_filter.mpr ⟨mem_range.mpr (by unfold f; omega),?_⟩
    simp [f,Nat.ModEq,Nat.add_mod]
  have hinj : Set.InjOn (fun i => i/q) (S : Set ℕ) := by
    intro x hx y hy h
    have he : x%q = y%q := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    dsimp at h
    rw [← Nat.div_add_mod x q,← Nat.div_add_mod y q,h,he]
  have hub : S.image (fun i => i/q) ⊆ range (n/q+1) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (mem_filter.mp hi).1).le))
  have ha := card_le_card hsub
  have hb := card_le_card hub
  rw [card_image_of_injective _ hf,card_range] at ha
  rw [card_image_of_injOn hinj,card_range] at hb
  exact ⟨ha,hb⟩

theorem count_error (hq : 1 ≤ q) (n r : ℕ) :
    |(count q r n:ℝ) - (n:ℝ)/q| ≤ 1 := by
  obtain ⟨ha,hb⟩ := count_limits hq n r
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h1 : ((n/q:ℕ):ℝ) ≤ (n:ℝ)/q := (le_div_iff₀ hq').mpr (by
    exact_mod_cast (Nat.div_mul_le_self n q))
  have h2 : (n:ℝ)/q < ((n/q:ℕ):ℝ)+1 := by
    apply (div_lt_iff₀ hq').mpr
    have h3 : n < (n/q+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (by omega)
    exact_mod_cast h3
  have hx := (Nat.cast_le (α:=ℝ)).mpr ha
  have hy := (Nat.cast_le (α:=ℝ)).mpr hb
  push_cast at hy
  rw [abs_le]; constructor <;> linarith

theorem count_interval (hq : 1 ≤ q) (hab : a ≤ b) (r : ℕ) :
    |((((Ioc a b).filter fun i => i ≡ r [MOD q]).card:ℝ) - expected a b / q)| ≤ 2 := by
  have h1 := abs_le.mp (count_error hq (b+1) r)
  have h2 := abs_le.mp (count_error hq (a+1) r)
  have he : count q r (a+1) + ((Ioc a b).filter fun i => i ≡ r [MOD q]).card = count q r (b+1) := by
    have hd : Disjoint (range (a+1)) (Ioc a b) := disjoint_left.mpr (by
      intro i h g
      have := mem_range.mp h
      have := mem_Ioc.mp g
      omega)
    have hu : range (b+1) = range (a+1) ∪ Ioc a b := by
      ext i
      simp only [mem_range,mem_union,mem_Ioc]; omega
    unfold count
    rw [hu,filter_union,card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]
  have hh := congrArg (Nat.cast (R:=ℝ)) he
  push_cast at h1 h2 hh
  rw [expected,sub_div,abs_le]
  simp only [add_div] at h1 h2
  constructor <;> linarith

theorem count_crt (he : 1 ≤ e) (hd : 1 ≤ d) (hc : e.Coprime d)
    (hab : a ≤ b) (hn : b ≤ n) :
    |((((Ioc a b).filter fun p => e ∣ n-p ∧ d ∣ p).card:ℝ) -
      expected a b / ((e:ℝ)*d))| ≤ 2 := by
  obtain ⟨r,hr,hr'⟩ := Nat.chineseRemainder hc n 0
  have h : ((Ioc a b).filter fun p => e ∣ n-p ∧ d ∣ p) =
      (Ioc a b).filter fun p => p ≡ r [MOD e*d] := by
    refine filter_congr fun p hp => ?_
    have h1 : p ≤ n := (mem_Ioc.mp hp).2.trans hn
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc,← Nat.modEq_iff_dvd' h1,
      ← Nat.modEq_zero_iff_dvd]
    exact and_congr ⟨fun hx => hx.trans hr.symm,fun hx => hx.trans hr⟩
      ⟨fun hx => hx.trans hr'.symm,fun hx => hx.trans hr'⟩
  rw [h,← Nat.cast_mul]
  exact count_interval (Nat.mul_pos he hd) hab r

#print axioms count_interval
#print axioms count_crt

end ZwsAudit.Zero
end
