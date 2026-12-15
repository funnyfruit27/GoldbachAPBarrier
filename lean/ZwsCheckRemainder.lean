import ZwsCheckThreshold

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! Isolate exactly what a polylogarithmic expansion can change. -/

def innerScore (N m : ℕ) : ℂ := if m ∈ middle N then (gain N m:ℂ) else 0

theorem exact_inner (n : 1024 ≤ N) :
    mixed N (innerScore N) = (both N:ℂ) := by
  have h : middle N ⊆ Ioc 0 N := by
    intro m w
    have a₀ := (mem_filter.mp w).1
    exact mem_Ioc.mpr ⟨Nat.zero_lt_of_lt (center_gt_one (by omega) a₀),
      (mem_center.mp a₀).1.le⟩
  unfold mixed both
  rw [← sum_subset h (f:=fun m => (testWeight m:ℂ)*innerScore N m)
        (fun i _ h₁ => by simp [innerScore,h₁]),Complex.ofReal_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [innerScore,ite_eq_left hm,← single_gain n (mem_filter.mp hm).1,Complex.ofReal_mul,mul_comm]

theorem remaining (u : SmallCharacterInput) {C A ε : ℝ}
    (c₀ : 0 ≤ C) (a₀ : 0 ≤ A) (ep : 0 < ε) :
    ∀ᶠ N in evenInfinity, ∀ f, light N C A f →
      ‖mixed N (innerScore N - f) - (both N:ℂ)‖ < ε * goal N := by
  filter_upwards [negligible u c₀ a₀ ep,eventually_even_ge 1024] with N w n
  intro f h
  have eq : mixed N (innerScore N - f) = mixed N (innerScore N) - mixed N f := by
    simp only [mixed,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [eq,exact_inner n,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact w _ h

#print axioms exact_inner
#print axioms remaining

end ZwsAudit
end
