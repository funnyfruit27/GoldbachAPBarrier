import ZwsCheckTight
import ZwsCheckImproved

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit.Nine
variable {N m p r q d : ℕ} {t x y : ℝ}

/-! Exact lower and upper estimates at three fixed parameters. -/

theorem upper_one (N : ℕ) (t : ℝ) : upper N t = evalAt 1 (corrAt N) t := by
  norm_num [upper,evalAt,half]
  ring

theorem upper_is_upper (n : 1024 ≤ N) (a₀ : 0<t) (a₁ : t ≤ 1/2) :
    both N ≤ upper N t := by
  have h := residual (r:=1) n le_rfl t
  have u := (net_loss_bounds (r:=1) n a₀.le a₁).1
  rw [upper_one,←samples n 1 a₀]
  norm_num at h
  linarith only [h,u]

theorem three_points (n : 1024 ≤ N) (a₀ : 0<t) (a₁ : t ≤ 1/4) :
    lower N t ≤ both N ∧ both N ≤ upper N (t/2) ∧
    upper N (t/2) - lower N t = (upper N t - upper N (t/2))/7 := by
  refine ⟨(blend_bound n a₀ a₁).1,upper_is_upper n (by positivity) (by linarith),?_⟩
  unfold lower upper blend
  rw [show t/2/2=t/4 by ring]
  ring

theorem fixed_bracket :
    ∀ᶠ N : ℕ in evenInfinity,
      lower N (1/4) ≤ both N ∧ both N ≤ upper N (1/8) ∧
      both N - lower N (1/4) < total N / 4096 ∧
      both N - lower N (1/4) < H N / 3800 := by
  filter_upwards [absolute_ceiling,raw_floor,eventually_even_ge 1024] with N w u n
  have a₀ := H_pos (show 1<N by omega)
  have b₀ := (mul_pos (by norm_num [floorScore]) a₀).trans u
  have v := three_points n (by norm_num : (0:ℝ)<1/4) le_rfl
  have z := (blend_bound n (by norm_num : (0:ℝ)<1/4) le_rfl).2
  refine ⟨v.1,?_,?_,?_⟩
  · convert v.2.1 using 2
    norm_num
  · linarith only [z,negative_le_total b₀]
  · linarith only [z,w.2,a₀]

theorem criterion (n : 1024 ≤ N) (g : 10 ≤ Real.log N)
    (a₀ : 0<t) (a₁ : t ≤ 1/4) (h : priceBudget N < 2 * lower N t) :
    threshold N < centralMass N := by
  have w := mul_le_mul_of_nonneg_left (blend_bound n a₀ a₁).1 (by norm_num : (0:ℝ)≤2)
  exact lt_of_not_ge fun v => h.not_ge (w.trans (thin_pair_price n g v))

theorem fixed_raw (N : ℕ) :
    7 * lower N (1/4) =
      4096*corr N (1/16) (1/16) - 640*corr N (1/8) (1/8) + 16*corr N (1/4) (1/4) := by
  norm_num [lower,blend,corrAt]
  ring

#print axioms three_points
#print axioms fixed_bracket
#print axioms criterion
#print axioms fixed_raw

end ZwsAudit.Nine
end
