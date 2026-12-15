import ZwsCheckCubeRaise

noncomputable section
open Filter Real Finset
open scoped Classical
namespace ZwsAudit.Cube
set_option exponentiation.threshold 12000
open ZwsAudit.Sieve ZwsAudit.Zero
open ZwsAudit.Balance hiding income
open scoped Topology
open ZwsAudit.Hinge
open AlpogeAquilaSmoothTail
open scoped ArithmeticFunction.vonMangoldt
open MeasureTheory SpectralChen
open ZwsAudit.Shell
variable {a b c d e g k l m n p q r s i j u v w x y z h t A B D E F G H J K M P Q R S X Y : ℕ}
  {L θ α β δ ε Z C T : ℝ} {U V W : Finset ℕ}

def clip (x : ℝ) := (max 0 x - max 0 (x-2*gap)) / (2*gap)
def profile := box (box clip)
def cubic := (2/gap) * ((2/gap) * (2/gap))

lemma clip_cont : Continuous clip := by unfold clip;fun_prop

lemma clip_limits (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 := by
  have h := Shell.gap_pos
  unfold clip
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

lemma clip_edge (x a : ℝ) (ha : 0 ≤ a) : |clip x - clip (x-a)| ≤ 1/gap * a := by
  have hh := Shell.gap_pos
  rw [clip,clip,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*gap),
    div_le_iff₀ (by positivity),show (1/gap)*a*(2*gap)=2*a by field_simp,abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

lemma first : Smooth 1 clip (2/gap) := by
  intro l hl hx u
  cases l with
  | nil =>
    rw [Wave.diff,List.prod_nil,mul_one,abs_of_nonneg (clip_limits u).1]
    exact (clip_limits u).2.trans (by norm_num [Shell.gap])
  | cons x xs =>
    have h : xs = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at hl;omega)
    subst xs
    have hh := hx _ List.mem_cons_self
    simpa only [Wave.diff,List.prod_cons,List.prod_nil,mul_one] using
      (clip_edge u x hh).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) Shell.gap_pos.le) hh)

theorem profile_regular : Regular profile cubic := by
  have h := Shell.gap_pos
  have h1 := raise_order clip_cont (by positivity) first
  exact raise_order (box_cont clip_cont) (by positivity) h1

lemma cubic_pos : 0 < cubic := by have := Shell.gap_pos;unfold cubic;positivity
lemma profile_bound (x : ℝ) : |profile x| ≤ 1 := by
  have h (s : ℝ) : |clip s| ≤ 1 := by
    rw [abs_of_nonneg (clip_limits s).1]
    exact (clip_limits s).2
  exact box_max (box_max h) x

#print axioms clip_limits
#print axioms clip_edge
#print axioms profile_regular
#print axioms profile_bound

end ZwsAudit.Cube
end
