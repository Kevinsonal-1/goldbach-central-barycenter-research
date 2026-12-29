import MaskKernel
import Quantitative
namespace Barycenter.ShiftMatrix
open Finset Real Barycenter.Uniform
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
variable {N t n r p q h v : ℕ} [NeZero N] {Q : ℕ → Prop} {f : ZMod N → ℝ}

omit [NeZero N] in
lemma finite_square {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    (∑ i∈s, w i)^2 ≤ (s.card:ℝ)*∑ i∈s,(w i)^2 := by
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one]
    using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) w

def face (f : ZMod N → ℝ) (u v : ZMod N) :=
  ∑ x : ZMod N,box4 f u v x

theorem face_cube (f : ZMod N → ℝ) :
    ∑ u,∑ v,(face f u v)^2 = Uniform.cube f := by
  unfold face Uniform.cube
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [sq,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [←mul_sum,Uniform.sum_translate]

lemma all_faces (f : ZMod N → ℝ) :
    ∑ u,∑ v, |face f u v| ≤ (N:ℝ)*Real.sqrt (Uniform.cube f) := by
  have h₀ : 0 ≤ Uniform.cube f := by
    rw [←face_cube]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hh := finite_square univ (fun u => ∑ v,|face f u v|)
  rw [card_univ,ZMod.card] at hh
  have h₁ (u : ZMod N) : (∑ v,|face f u v|)^2 ≤ (N:ℝ)*∑ v,(face f u v)^2 := by
    simpa only [sq_abs,card_univ,ZMod.card] using finite_square univ (fun v => |face f u v|)
  have h₂ := sum_le_sum (s:=univ) fun u _ => h₁ u
  rw [←mul_sum,face_cube] at h₂
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt h₀,sq (N:ℝ),mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

def du (n r : ℕ) : ZMod N := 2*(r:ZMod N)-2*n
def dv (p q : ℕ) : ZMod N := 4*(p:ZMod N)-4*q

theorem sub_faces (hN : 100*t<N) (f : ZMod N → ℝ) (n p : ℕ) :
    ∑ r∈rows t,∑ q∈columns t,|face f (du n r) (dv p q)| ≤ (N:ℝ)*Real.sqrt (Uniform.cube f) := by
  have h₁ : Set.InjOn (du (N:=N) n) (rows t) := by
    intro x hx y hy h
    have ha := mem_Icc.mp hx
    have hb := mem_Icc.mp hy
    have he : (((2*x:ℕ):ZMod N)) = ((2*y:ℕ):ZMod N) := by
      push_cast; exact sub_left_inj.mp h
    apply_fun ZMod.val at he
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at he
    omega
  have h₂ : Set.InjOn (dv (N:=N) p) (columns t) := by
    intro x hx y hy h
    have ha := mem_Icc.mp hx
    have hb := mem_Icc.mp hy
    have he : (((4*x:ℕ):ZMod N)) = ((4*y:ℕ):ZMod N) := by
      push_cast; exact sub_right_inj.mp h
    apply_fun ZMod.val at he
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at he
    omega
  rw [←sum_image (f:=fun u => ∑ q∈columns t, |face f u (dv p q)|) h₁]
  refine le_trans ?_ (all_faces f)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ ((rows t).image (du n))) (fun _ _ _ =>
    sum_nonneg fun _ _ => abs_nonneg _))
  refine sum_le_sum fun u _ => ?_
  rw [←sum_image (f:=fun v => |face f u v|) h₂]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _

#print axioms all_faces
#print axioms sub_faces
end
end Barycenter.ShiftMatrix
