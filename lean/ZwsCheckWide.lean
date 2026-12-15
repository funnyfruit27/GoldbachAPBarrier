import ZwsCheckEvery
import ZwsCheckRatio

noncomputable section
open SpectralChen Finset Filter
open scoped Classical Topology ArithmeticFunction.vonMangoldt
namespace ZwsAudit.Windows
variable {N X m n p j r A M J : ℕ} {t x y : ℝ}

open Nine SpectralChen.Wave

def Passes (n : ℕ) :=
  |both n/H n - mainRate| ≤ 1 / (2*Real.log n) ∧
  (∀ t : ℝ, 0<t → t≤1/4 → 29/1000 * H n < lower n t ∧ priceBudget n < 2*lower n t) ∧
  (∀ j : ℕ, 1≤j → H n/50 < filteredNet j n ∧ priceBudget n < 2*filteredNet j n) ∧
  threshold n < centralMass n

theorem old_cost (w : 1024≤n) (v : 1≤j) :
    both n - filteredNet j n ≤ 9/1024 * negativeMass n := by
  rcases eq_or_lt_of_le v with e | e
  · subst j; exact old_improved w
  have h : (1/64:ℝ)^j ≤ (1/64:ℝ)^2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact (filter_bounds w (by omega : j≠0)).2.trans
    (mul_le_mul_of_nonneg_right (h.trans (by norm_num))
      (sum_nonneg fun _ _ => le_max_right ..))

theorem pass_if_regular :
    ∀ᶠ n : ℕ in evenInfinity, Regular n (n / Real.log n) → Passes n := by
  have v : ∀ᶠ n : ℕ in evenInfinity, 2000 ≤ Real.log n :=
    (Sampling.log_nat_top.eventually (eventually_ge_atTop 2000)).filter_mono inf_le_left
  filter_upwards [eventually_even_ge 1024,absolute_ceiling,v] with n u a l
  intro w
  have h := score_near u (by linarith) w
  have s := H_pos (show 1<n by omega)
  have r : 59/2000 * H n < both n := by
    have e : 1/(2*Real.log n) ≤ 1/4000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have g : 119/4000 < mainRate := by norm_num [mainRate,c,b,gap]
    rw [←lt_div_iff₀ s]
    linarith only [g,(abs_le.mp h).1,e]
  have k₀ : (1:ℝ) ≤ k n := by exact_mod_cast (show 1 ≤ k n from le_max_left ..)
  have y : priceBudget n ≤ H n/312500 :=
    div_le_div_of_nonneg_left s.le (by norm_num) (by linarith)
  have new₀ : ∀ t : ℝ, 0<t → t≤1/4 → 29/1000 * H n < lower n t ∧
      priceBudget n < 2*lower n t := by
    intro t ht ht'
    have z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le ht' 4)
      (show 0 ≤ negativeMass n from sum_nonneg fun _ _ => le_max_right ..)
    have p : 29/1000 * H n < lower n t := by
      linarith only [r,a.2,s,z,(blend_bound u ht ht').2]
    exact ⟨p,by linarith only [p,y,s]⟩
  refine ⟨h,new₀,?_,criterion (t:=1/4) u (by linarith) (by norm_num) le_rfl
    (new₀ _ (by norm_num) le_rfl).2⟩
  intro j v₀
  have p : H n/50 < filteredNet j n := by
    linarith only [r,a.2,s,old_cost u v₀]
  exact ⟨p,by linarith only [p,y,s]⟩

theorem widen {δ δ' : ℝ} (h : Regular n δ) (v : δ ≤ δ') : Regular n δ' :=
  fun i j e f => (h i j e f).trans v

theorem almost_everywhere (A B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ S : Finset ℕ,
      S ⊆ block X ∧ (S.card:ℝ) ≤ X / Real.log X ^ A ∧
      ∀ n ∈ block X, n ∉ S → Regular n (X/Real.log X ^ B) ∧ Passes n := by
  obtain ⟨d,w⟩ := eventually_even_iff.mp pass_if_regular
  filter_upwards [regular_almost_all A (B+2),eventually_ge_atTop (max d 2),
    Sampling.log_nat_top.eventually (eventually_ge_atTop 2)] with X z y l
  obtain ⟨S,g,h,r⟩ := z
  refine ⟨S,g,h,?_⟩
  intro n v q
  have t := mem_block.mp v
  have a := max_le_iff.mp y
  have b : 1 ≤ Real.log X := by linarith
  have b₀ : 0 < Real.log X := by linarith
  have small (i : ℕ) (k₁ : i ≤ B+2) : Regular n (X / Real.log X ^ i) :=
    widen (r n v q) (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (by positivity) (pow_le_pow_right₀ b k₁))
  exact ⟨small B (by omega),w n (a.1.trans t.1) t.2.2
    (widen (small 2 (by omega)) (allowance v l a.2))⟩

def failures (X : ℕ) := (block X).filter (fun n => ¬ Passes n)

theorem failure_count (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ((failures X).card:ℝ) ≤ X / Real.log X ^ A := by
  filter_upwards [almost_everywhere A 0] with X h
  obtain ⟨S,_,v,w⟩ := h
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) v
  intro n hn
  obtain ⟨g,e⟩ := mem_filter.mp hn
  exact Classical.byContradiction fun a => e (w n g a).2

#print axioms pass_if_regular
#print axioms almost_everywhere
#print axioms failure_count

end ZwsAudit.Windows
end
