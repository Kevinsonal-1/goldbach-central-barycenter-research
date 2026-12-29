import DenseCore

namespace Barycenter.ShiftMatrix.Dense
open Finset Real Barycenter.Uniform
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
variable {N t n r p q h v : ℕ} [NeZero N] {Q : ℕ → ℕ → Prop} {f : ZMod N → ℝ}
open Triple

def agrees (f : ZMod N → ℝ) (v t : ℕ) : Prop :=
  ∀ s : ℕ, 2*t ≤ s → s ≤ 16*t → (f s:ℂ) = (rwgt v.primesLE - pwgt v) s

def sample (Q : ℕ → ℕ → Prop) (f : ZMod N → ℝ) (x : ZMod N) (n p : ℕ) :=
  if support Q n p then f (x+2*n-4*p) else 0

def part (Q : ℕ → ℕ → Prop) (f : ZMod N → ℝ) (x : ZMod N) (n r p : ℕ) :=
  sample Q f x n p * sample Q f x r p

def inner (Q : ℕ → ℕ → Prop) (f : ZMod N → ℝ) (t n r : ℕ) (x : ZMod N) :=
  ∑ p∈columns t, part Q f x n r p

omit [NeZero N] in
lemma sample_at (ha : agrees f v t) (hh : h∈shifts t) (hn : n∈rows t)
    (hp : p∈columns t) :
    (sample Q f h n p:ℂ) = K Q v h n p := by
  have h₁ := mem_Icc.mp hh
  have h₂ := mem_Icc.mp hn
  have h₃ := mem_Icc.mp hp
  have hd : 4*p≤2*n+h := by omega
  have he : ((2*n+h-4*p:ℕ):ZMod N) = (h:ZMod N)+2*n-4*p := by
    rw [Nat.cast_sub hd]
    push_cast
    ring
  unfold sample K
  split
  · rw [←he,ha _ (by omega) (by omega)]
  · simp

omit [NeZero N] in
lemma corr_at (ha : agrees f v t) (hh : h∈shifts t) (hn : n∈rows t)
    (hr : r∈rows t) :
    ‖corr Q t v h n r‖^2 = (inner Q f t n r h)^2 := by
  have he : corr Q t v h n r = (inner Q f t n r h:ℂ) := by
    unfold corr inner
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [←sample_at ha hh hn hp,←sample_at ha hh hr hp,part,Complex.ofReal_mul,Complex.conj_ofReal]
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem complete (hN : 100*t<N) (ha : agrees f v t)
    (hn : n∈rows t) (hr : r∈rows t) :
    ∑ h∈shifts t,‖corr Q t v h n r‖^2 ≤ ∑ x,(inner Q f t n r x)^2 := by
  have hi : Set.InjOn (fun k : ℕ => (k:ZMod N)) (shifts t) := by
    intro x hx y hy he
    have hu := mem_Icc.mp hx
    have hv := mem_Icc.mp hy
    change (x:ZMod N)=(y:ZMod N) at he
    apply_fun ZMod.val at he
    rwa [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at he
  refine le_trans (b:=∑ h∈shifts t,(inner Q f t n r h)^2)
    (le_of_eq (sum_congr rfl fun _ hh => corr_at ha hh hn hr)) ?_
  rw [←sum_image (f:=fun x => (inner Q f t n r x)^2) hi]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem face_factor (Q : ℕ → ℕ → Prop) (f : ZMod N → ℝ) (n r p q : ℕ) :
    ∑ x,part Q f x n r p * part Q f x n r q ≤ |face f (du n r) (dv p q)| := by
  by_cases h₁ : support Q n p
  case neg => simp [part,sample,h₁]
  by_cases h₂ : support Q r p
  case neg => simp [part,sample,h₂]
  by_cases h₃ : support Q n q
  case neg => simp [part,sample,h₃]
  by_cases h₄ : support Q r q
  case neg => simp [part,sample,h₄]
  refine le_trans ?_ (le_abs_self _)
  rw [face,←Uniform.sum_translate' (2*(n:ZMod N)-4*p) (box4 f (du n r) (dv p q))]
  apply le_of_eq
  refine sum_congr rfl fun x _ => ?_
  simp only [part,sample,h₁,h₂,h₃,h₄,ite_true,box4,Uniform.diff,du,dv]
  ring_nf

#print axioms complete
#print axioms face_factor
end
end Barycenter.ShiftMatrix.Dense


namespace Barycenter.ShiftMatrix.Dense
open Finset Real Barycenter.Uniform
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
variable {N t n r p q h v : ℕ} [NeZero N] {Q : ℕ → ℕ → Prop} {f : ZMod N → ℝ}

lemma one_pair (Q : ℕ → ℕ → Prop) (f : ZMod N → ℝ) (t n r : ℕ) :
    ∑ x,(inner Q f t n r x)^2 ≤
    ∑ p∈columns t,∑ q∈columns t,|face f (du n r) (dv p q)| := by
  simp_rw [inner,sq,sum_mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro p _
  rw [sum_comm]
  exact sum_le_sum fun q _ => face_factor Q f n r p q

lemma all_pairs (Q : ℕ → ℕ → Prop) (f : ZMod N → ℝ) (hN : 100*t<N) (n : ℕ) :
    ∑ r∈rows t,∑ x,(inner Q f t n r x)^2 ≤
      (columns t).card*((N:ℝ)*Real.sqrt (Uniform.cube f)) := by
  refine (sum_le_sum (s:=rows t) fun r _ => one_pair Q f t n r).trans ?_
  rw [sum_comm,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun p _ => sub_faces hN f n p

omit [NeZero N] in
lemma by_shift (Q : ℕ → ℕ → Prop) (t v h : ℕ) :
    rowCost Q t v h ^ 2 ≤ ((rows t).card:ℝ)^2 *
      ∑ n∈rows t,∑ r∈rows t,‖corr Q t v h n r‖^2 := by
  unfold rowCost
  refine (finite_square (rows t) _).trans ?_
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  exact sum_le_sum fun n _ => finite_square (rows t) _

lemma total_squares (Q : ℕ → ℕ → Prop) (hN : 100*t<N) (ha : agrees f v t) :
    ∑ h∈shifts t,∑ n∈rows t,∑ r∈rows t,‖corr Q t v h n r‖^2 ≤
      (rows t).card*((columns t).card*((N:ℝ)*Real.sqrt (Uniform.cube f))) := by
  rw [sum_comm,←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun n hn => ?_
  rw [sum_comm]
  exact le_trans (sum_le_sum fun r hr => complete hN ha hn hr) (all_pairs Q f hN n)

theorem cube_score (Q : ℕ → ℕ → Prop) (ht : 1≤t) (hN : 100*t<N) (ha : agrees f v t) :
    (score Q t v)^2 ≤ 96*(t:ℝ)^5*N*Real.sqrt (Uniform.cube f) := by
  have hh : ((shifts t).card:ℝ) ≤ 4*t := by
    exact_mod_cast (show (shifts t).card ≤ 4*t by rw [shifts,Nat.card_Icc];omega)
  have hn : ((rows t).card:ℝ) ≤ 2*t := by
    exact_mod_cast (show (rows t).card ≤ 2*t by rw [rows,Nat.card_Icc];omega)
  have hp : ((columns t).card:ℝ) ≤ 3*t := by
    exact_mod_cast (show (columns t).card ≤ 3*t by rw [columns,Nat.card_Icc];omega)
  have h₁ := sum_le_sum (s:=shifts t) fun h _ => by_shift Q t v h
  rw [←mul_sum] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (total_squares Q hN ha) (sq_nonneg _))
  have h₃ := (finite_square (shifts t) (rowCost Q t v)).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity))
  refine h₃.trans ?_
  calc
    _ ≤ 4*t*((2*(t:ℝ))^2*(2*t*(3*t*((N:ℝ)*Real.sqrt (Uniform.cube f))))) := by gcongr
    _ = _ := by ring

#print axioms one_pair
#print axioms cube_score
end
end Barycenter.ShiftMatrix.Dense

