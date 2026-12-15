import ZwsCheckQuintAbel
import ZwsCheckQuintScale

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Quint
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve
open ZwsAudit.Zero hiding line
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open SpectralChen
open ZwsAudit.Center

variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def lineError (n a b d : ℕ) :=
  ∑ p ∈ Ioc a b, residual n d p * form d (n-p)

theorem line_bound (hw : Window n a b) (hc : 0 ≤ C) (h : Rows n a b C)
    (hd : d ∈ band n) : |lineError n a b d| ≤ major C n d * form d n := by
  have ha : (d:ℝ) ≤ a := by
    refine (in_band hd).2.1.trans ?_
    rw [sqrt_eq_rpow]
    exact root_range hw le_rfl
  have hb := h d (in_band hd).1 (by exact_mod_cast ha)
  have hm : Antitone (fun p : ℕ => form d (n-p)) :=
    fun _ _ h' => form_mono _ (Nat.sub_le_sub_left h' _)
  refine (abel (f:=residual n d) (C:=major C n d) hw.sorted hm (fun _ => form_nn _ _)
    (fun j h₁ h₂ => ?_)).trans ?_
  · rw [first_rows h₁]
    exact hb _ h₁ h₂
  have hx : 0 < log n := by linarith [hw.high]
  exact mul_le_mul_of_nonneg_left (form_mono _ (Nat.sub_le ..))
    (by unfold major; positivity)

def correction (n a b : ℕ) := ∑ d ∈ band n, mob d * lineError n a b d

theorem error_bound (hw : Window n a b) (hc : 0 ≤ C) (h : Rows n a b C) :
    |correction n a b| ≤ asymPrice (15728640*C) n := by
  have hn := hw.large
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (account (by omega : 1<n) hc))
  apply sum_le_sum
  intro d hd
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Zero.mob_le d)).trans (line_bound hw hc h hd)

#print axioms line_bound
#print axioms error_bound

end ZwsAudit.Quint
end
