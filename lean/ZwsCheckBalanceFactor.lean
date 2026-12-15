import ZwsCheckSieveResidual

noncomputable section
open SpectralChen Finset Filter MeasureTheory
open LixiangAnalyticNumberTheory.PrimeDistribution
open scoped Classical Topology ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ComplexConjugate
namespace ZwsAudit.Balance
open SpectralChen.Wave ZwsAudit.Sieve
variable {n m a b i j r p q d s u v X Y M A B C D R : ℕ} {x y t H K ε δ : ℝ} {w F : ℕ → ℝ}

def first (u : ℕ) (w : ℕ → ℝ) := ∀ d ∈ Icc 1 u, w d = (ArithmeticFunction.moebius d : ℝ)
def profile (D : ℕ) (w : ℕ → ℝ) (r : ℕ) :=
  ∑ d ∈ Icc 1 D, if d ∣ r then w d else 0

def tail (u D : ℕ) (w : ℕ → ℝ) (m : ℕ) :=
  ∑ s ∈ m.divisors, if u < s ∧ u < m/s then profile D w (m/s) * Λ s else 0
def both (u D : ℕ) (w : ℕ → ℝ) (m : ℕ) :=
  ∑ s ∈ m.divisors, if u < s then profile D w (m/s) * Λ s else 0

theorem profile_small (hu : u ≤ D) (hw : first u w) (hr : 1 ≤ r) (hr' : r ≤ u) :
    profile D w r = if r = 1 then 1 else 0 := by
  have h : (Icc 1 D).filter (· ∣ r) = r.divisors := by
    ext d
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,by omega⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hr,
      (Nat.le_of_dvd hr h.1).trans (hr'.trans hu)⟩,h.1⟩⟩
  rw [profile,← sum_filter,h]
  calc
    _ = ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ) := by
      refine sum_congr rfl fun d hd => hw d (mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd hr (Nat.dvd_of_mem_divisors hd)).trans hr'⟩)
    _ = _ := by
      have hv := congrArg (fun f : ArithmeticFunction ℝ => f r)
        (ArithmeticFunction.coe_zeta_mul_coe_moebius (R:=ℝ))
      simpa only [ArithmeticFunction.coe_zeta_mul_apply,ArithmeticFunction.one_apply,
        ArithmeticFunction.intCoe_apply] using hv

theorem split (hu : 1 ≤ u) (hd : u ≤ D) (hw : first u w) (hm : u < m) :
    both u D w m = Λ m + tail u D w m := by
  have hs : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  have hx (s) (hs : s ∈ m.divisors) :
      (if u < s then profile D w (m/s) * Λ s else 0) =
        (if m = s then Λ s else 0) +
        if u < s ∧ u < m/s then profile D w (m/s) * Λ s else 0 := by
    have hp := Nat.pos_of_mem_divisors hs
    have h1 := Nat.le_of_dvd (by omega : 0 < m) (Nat.dvd_of_mem_divisors hs)
    have h2 := Nat.div_pos h1 hp
    by_cases he : m = s
    · subst s
      simp only [ite_eq_left hm,Nat.div_self hp]
      simp [profile_small hd hw le_rfl hu,hu.not_gt]
    have hn : m/s ≠ 1 := fun h => he (by
      have := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hs)
      rw [h,one_mul] at this
      exact this.symm)
    by_cases ht : u < m/s
    · simp [ht,he]
    simp [ht,he,profile_small hd hw h2 (le_of_not_gt ht),hn]
  rw [both,tail,sum_congr rfl hx,sum_add_distrib,sum_ite_eq _ m (fun s : ℕ => Λ s),ite_eq_left hs]

#print axioms profile_small
#print axioms split

end ZwsAudit.Balance
end
