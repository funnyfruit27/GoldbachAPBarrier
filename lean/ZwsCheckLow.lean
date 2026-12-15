import ZwsCheckTwist

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! The exact small-character theorem is an explicit input to this section.
The accepted source was inspected, not added to the axiom list. -/

def SmallCharacterInput : Prop :=
    (by
  classical
  exact ∀ z C D : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ C → 0 ≤ D →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 3 ≤ Y → ∀ q : ℕ, ∀ [NeZero q],
      (q : ℝ) ≤ (Real.log Y) ^ C → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖(Finset.Ioc 0 ⌊Y⌋₊).sum (fun n =>
          ((if Squarefree n then z ^ ArithmeticFunction.cardFactors n else 0 : ℝ) : ℂ) *
            χ (n : ZMod q))‖ ≤ K * Y * (Real.log Y) ^ (-D))

theorem transfer_character (u : SmallCharacterInput) {C D : ℝ}
    (c₀ : 0 ≤ C) (d₀ : 0 ≤ D) : smallEstimate testWeight C D :=
  extract (u _ C D (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) c₀ d₀)
    (u 1 C D (by norm_num) le_rfl c₀ d₀)

def mixed (N : ℕ) (f : ℕ → ℂ) :=
  ∑ m ∈ Finset.Ioc 0 N, (testWeight m:ℂ) * f m

def SmallMode (N : ℕ) (C : ℝ) (f : ℕ → ℂ) :=
  ∃ q : ℕ, ∃ _hq : NeZero q, (q:ℝ) ≤ (Real.log N)^C ∧
    ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 ∧ ∀ m : ℕ, f m = χ (m:ZMod q)

def light (N : ℕ) (C A : ℝ) (f : ℕ → ℂ) :=
  ∃ n : ℕ, ∃ (g : Fin n → ℕ → ℂ) (d : Fin n → ℂ),
    (∀ i, SmallMode N C (g i)) ∧ (∑ i, ‖d i‖) ≤ (Real.log N)^A ∧
    ∀ m, f m = ∑ i, d i * g i m

theorem mixed_sum (N n : ℕ) (g : Fin n → ℕ → ℂ) (d : Fin n → ℂ) :
    mixed N (fun m => ∑ i, d i * g i m) = ∑ i, d i * mixed N (g i) := by
  unfold mixed
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem light_bound (u : SmallCharacterInput) {C A : ℝ}
    (c₀ : 0 ≤ C) (a₀ : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 3 ≤ N → ∀ f, light N C A f →
      ‖mixed N f‖ ≤ K*N / Real.log N ^ 5 := by
  obtain ⟨K,v,w⟩ := transfer_character u c₀ (show 0 ≤ A+5 by linarith)
  refine ⟨K,v,?_⟩
  intro N hn f e₁
  have j : (3:ℝ) ≤ N := by exact_mod_cast hn
  have l := Real.log_pos (by linarith : 1 < (N:ℝ))
  obtain ⟨n,g,d,gm,dm,t₁⟩ := e₁
  have z : ∀ i, ‖mixed N (g i)‖ ≤ K*N*(Real.log N)^(-(A+5)) := by
    intro i
    obtain ⟨q,hq,h,χ,b₁,g₁⟩ := gm i
    have v₁ := @w (N:ℝ) j q hq h χ b₁
    simpa only [mixed,Nat.floor_natCast,g₁] using v₁
  rw [show f = _ from funext t₁,mixed_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, ‖d i‖ * (K*N*(Real.log N)^(-(A+5))) := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (z i) (norm_nonneg _)
    _ ≤ (Real.log N)^A * (K*N*(Real.log N)^(-(A+5))) := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right dm (by positivity)
    _ = _ := by
      rw [Real.rpow_neg l.le,Real.rpow_add l,show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      field_simp

#print axioms transfer_character
#print axioms light_bound

end ZwsAudit
end
