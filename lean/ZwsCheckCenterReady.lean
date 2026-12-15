import ZwsCheckCenterHigh

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Center
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def Prepared (F : ℕ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (η Z : ℝ), 0 < η → Z < 1/2 →
    ∀ᶠ n : ℕ in atTop, Even n →
     (∀ t ∈ Set.Icc (0:ℝ) Z, |F n t - bench n| ≤ C * bench n) ∧
     (∀ t ∈ Set.Icc η Z, |F n t - bench n| ≤ η * bench n)

def hinge (n : ℕ) (t : ℝ) := Hinge.score n (n/2) (5*n/8) (ramp t)

theorem prepared (g : Global) : Prepared hinge := by
  obtain ⟨C,hC,hb⟩ := bounded g
  refine ⟨1+C,by positivity,fun η Z he hz => ?_⟩
  filter_upwards [whole_window,error g (sub_pos.mpr hz),uniform_main g he,
    tiny (by norm_num : (0:ℝ)<1),tiny (show 0 < η/2 by positivity),
    eventually_ge_atTop 72] with n hw h hm h0 h1 hn ev
  have h2 (t : ℝ) (ht : t ≤ Z) :
      |hinge n t - bench n| ≤ tol n 1 +
        |expected (n/2) (5*n/8) * Hinge.average n t - bench n| :=
    (abs_sub_le _ _ _).trans (add_le_add (h ev _ (by linarith only [ht])) le_rfl)
  constructor
  · intro t ht
    refine (h2 t ht.2).trans ?_
    have h3 : |expected (n/2) (5*n/8) * Hinge.average n t - bench n| ≤ C*bench n := by
      rw [bench,← mul_sub,abs_mul,abs_of_nonneg (expected_range (hw ev).1).1,mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hb n t (by omega) ev ht.1) (expected_range (hw ev).1).1
    linarith only [h3,h0 ev]
  intro t ht
  exact (h2 t ht.2).trans (by linarith only [hm ev t ht.1,h1 ev])

#print axioms prepared

end ZwsAudit.Center
end
