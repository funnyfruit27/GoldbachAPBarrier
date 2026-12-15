import Conjectures.Goldbach.ZwsSpectral.ReflectedSumsGroup

noncomputable section
open SpectralChen SpectralChen.Wave Finset Filter
open scoped Classical Topology
namespace ZwsAudit
variable {N m p r q : ℕ} {t x y Q : ℝ}

/-! Evaluate the four published waves using the exact stops, not rounded constants. -/

def Hidden (N m : ℕ) := ∀ r : ℕ, r.Prime → r ∣ m → b ≤ len N r

def Profile (N m : ℕ) :=
  ((reflectedWaves N).A m, (reflectedWaves N).B m,
   (reflectedWaves N).U m, (reflectedWaves N).V m)

theorem flat_X {l : List ℝ} (h : ∀ u∈l, b ≤ u) (nt : 0 ≤ t) (bt : t ≤ b) :
    X l t = t ∧ Y l t = t^2 := by
  induction l with
  | nil => simp only [X,Y,diff,ramp_pos nt,and_self]
  | cons u l ih =>
    have lB := fun v hv => h v (List.mem_cons_of_mem u hv)
    have h₁ : t ≤ u := bt.trans (h u List.mem_cons_self)
    have h₂ : ∀ v∈l, 0 ≤ v := fun v hv => b_pos.le.trans (lB v hv)
    rw [X_inert h₂ h₁,Y_inert h₂ h₁]
    exact ih lB

theorem hidden_lengths (hm : Hidden N m) :
    ∀ u ∈ lengths N m, b ≤ u := by
  intro u hu
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
  have z := List.mem_dedup.mp hp
  exact hm p (Nat.prime_of_mem_primeFactorsList z) (Nat.dvd_of_mem_primeFactorsList z)

theorem hidden_prime (hn : 1024 ≤ N) (hc : m ∈ center N) (hp : m.Prime) :
    Hidden N m := by
  intro r hr h
  have e₀ := (Nat.dvd_prime hp).mp h
  rcases e₀ with f|rfl
  · exact False.elim (hr.ne_one f)
  · exact b_le.trans ((by norm_num : (2:ℝ)/5 ≤ 4/5).trans (center_log hn hc))

theorem hidden_product (hp : p.Prime) (hq : q.Prime)
    (hx : b ≤ len N p) (hy : b ≤ len N q) : Hidden N (p*q) := by
  intro r hr h
  rcases hr.dvd_mul.mp h with z|z
  · rcases (Nat.dvd_prime hp).mp z with h|h
    · exact False.elim (hr.ne_one h)
    · exact h.symm ▸ hx
  · rcases (Nat.dvd_prime hq).mp z with h|h
    · exact False.elim (hr.ne_one h)
    · exact h.symm ▸ hy

theorem flat_profile (h : Hidden N m) :
    Profile N m = (a / Real.sqrt a, b / Real.sqrt a, c / Real.sqrt c,
      ((alpha-beta*e)*e + (beta/2)*e^2 - j*c) / Real.sqrt c) := by
  have g := hidden_lengths h
  have x₁ := flat_X g a_pos.le (show a ≤ b by norm_num [a,b,gap])
  have x₂ := flat_X g b_pos.le le_rfl
  have x₃ := flat_X g c_pos.le (show c ≤ b by norm_num [c,b,gap])
  have x₄ := flat_X g (t:=e) (by norm_num [e,gap]) (by norm_num [e,b,gap])
  simp only [Profile, reflectedWaves, Wave.A, Wave.B, Wave.U, Wave.V, rawV,
    x₁.1,x₂.1,x₃.1,x₄.1,x₄.2]

theorem flat_F (h : Hidden N m) : (reflectedWaves N).F m = b := by
  change A (lengths N m) * B (lengths N m) = b
  have g := hidden_lengths h
  rw [AB,(flat_X g a_pos.le (show a ≤ b by norm_num [a,b,gap])).1,
    (flat_X g b_pos.le le_rfl).1,mul_div_cancel_left₀ _ a_pos.ne']

theorem big_len (hn : 1 < N) (_hp : p.Prime) (h : N^2 ≤ p^5) :
    b ≤ len N p := by
  have n : 1 < (N:ℝ) := by exact_mod_cast hn
  have s : (N:ℝ)^2 ≤ (p:ℝ)^5 := by exact_mod_cast h
  have l := Real.log_le_log (by positivity) s
  rw [Real.log_pow,Real.log_pow] at l
  refine b_le.trans ((le_div_iff₀ (Real.log_pos n)).mpr ?_)
  norm_num at l
  linarith

theorem identical (hn : 1024 ≤ N) (hc : m ∈ center N) (hm : m.Prime)
    (hp : p.Prime) (hq : q.Prime) (hx : N^2 ≤ p^5) (hy : N^2 ≤ q^5) :
    Profile N (p*q) = Profile N m := by
  have n : 1<N := by omega
  rw [flat_profile (hidden_product hp hq (big_len n hp hx) (big_len n hq hy)),
      flat_profile (hidden_prime hn hc hm)]

#print axioms identical
#print axioms flat_F

end ZwsAudit
end
