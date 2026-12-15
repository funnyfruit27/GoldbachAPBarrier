import ZwsCheckCapLimit

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Cap
open LixiangAnalyticNumberTheory.AdditiveNumberTheory
open SpectralChen.Wave ZwsAudit.Sieve ZwsAudit.Balance ZwsAudit.Zero ZwsAudit.Positive
variable {n m a b i j r p q d s u v e k Q X Y M A B C D R z : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}
variable {S T W P R₀ U V : Finset ℕ} {J : Finset (Finset ℕ)} {Z : ℕ}

def strip (n : ℕ) (t x : ℝ) :=
  ∑ r ∈ factorsAt n t x, Real.log r * row n (n/2) (5*n/8) r (level n (1/2))

theorem strip_join (hn : 1 ≤ n) (h1 : t ≤ H) (h2 : H ≤ x) :
    strip n t H + strip n H x = strip n t x := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h3 := Real.rpow_le_rpow_of_exponent_le hn' h1
  have h4 := Real.rpow_le_rpow_of_exponent_le hn' h2
  have hd : Disjoint (factorsAt n t H) (factorsAt n H x) := by
    intro S hs ht r hr
    exact ((in_factors.mp (ht hr)).2.1.not_ge (in_factors.mp (hs hr)).2.2.1).elim
  have he : factorsAt n t H ∪ factorsAt n H x = factorsAt n t x := by
    ext r
    simp only [mem_union,in_factors]
    refine ⟨?_,fun h => ?_⟩
    · rintro (h|h)
      · exact ⟨h.1,h.2.1,h.2.2.1.trans h4,h.2.2.2⟩
      exact ⟨h.1,h3.trans_lt h.2.1,h.2.2⟩
    rcases le_or_gt (r:ℝ) ((n:ℝ)^H) with hh|hh
    · exact Or.inl ⟨h.1,h.2.1,hh,h.2.2.2⟩
    exact Or.inr ⟨h.1,hh,h.2.2⟩
  rw [strip,strip,strip,← sum_union hd,he]

theorem strip_contains (hw : Window n (n/2) (5*n/8)) (hv : Hinge.band x H) (t : ℝ) :
    Hinge.prime3 n (n/2) (5*n/8) t x ≤ strip n t x :=
  triple_upper hw hv (by linarith only [hv.2.1,hv.2.2] : (1:ℝ)/2 < 1-x) t

theorem row_decreasing (hw : Window n a b) (hu : u ≤ v) (r : ℕ) :
    row n a b r v ≤ row n a b r u := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => log_weight_nn hw (mem_filter.mp hp).1)
  intro p hp
  obtain ⟨ht,s,hs,hv,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨ht,s,hs,hu.trans_lt hv,he⟩

theorem strip_linear (g : Global) (ht : 0 < t) (hx : t ≤ x) (hv : x < 1/2)
    (hy : 0 < y) (hr : x+2*y < 1/2) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      strip n t x ≤ slopePrice t x ε y * bench n := by
  obtain ⟨U,K,hK,h⟩ := all_rows g ht hy (show x+2*y < 1 by linarith) he
  have hx' : x ≤ 1 := hv.le.trans (by norm_num)
  filter_upwards [whole_window,h,mertens_multipliers ht hx he,
    charge_small U hK.le hx' hr he t] with n hw hn hm hc ev
  have hw' := (hw ev).1
  have hZ : level n y ≤ level n (1/2) := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (by have := hw'.large;omega : 1 ≤ n)) (by linarith))
  have hu := fun (r : ℕ) (ha : r ∈ factorsAt n t x) =>
    mul_le_mul_of_nonneg_left ((row_decreasing hw' hZ r).trans (hn ev hw' r ha))
      (Real.log_nonneg (by exact_mod_cast (in_factors.mp ha).1.pos : 1 ≤ (r:ℝ)))
  refine (sum_le_sum hu).trans ?_
  simp only [mul_add,sum_add_distrib]
  rw [slopePrice,add_mul]
  exact add_le_add (sum_main hw' ev hy he hm) (hc ev)

theorem strip_cap (g : Global) (ht : 0 < t) (hx : t ≤ x) (hv : x < 1/2)
    (hK : cost t x < K) :
    ∀ᶠ n : ℕ in atTop, Even n →
      strip n t x < K * bench n := by
  obtain ⟨ε,y,he,hy,hr,h⟩ := cost_limit hv hK
  filter_upwards [strip_linear g ht hx hv hy hr he,eventually_ge_atTop 72]
    with n hn hl ev
  exact (hn ev).trans_lt (mul_lt_mul_of_pos_right h (Hinge.bench_pos hl ev))

#print axioms strip_join
#print axioms strip_cap

end ZwsAudit.Cap
end
