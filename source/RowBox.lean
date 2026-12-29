-- Three-dimensional adaptation of the translation argument from MeetShift / MeetPeriod.
-- The finite-box comparison originates in Barycenter.Cube.shifted_block.
import Mathlib
/- The boundary comparison follows the six-coordinate argument in
   Barycenter.Cube.shifted_block, with arbitrary translations here. -/
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

abbrev Dim := Fin 3
abbrev Point := Dim → ℕ
abbrev Vec (p : ℕ) := Dim → ZMod p

def block (N : ℕ) : Finset Point := Fintype.piFinset fun _ => range N

lemma block_mem {N : ℕ} {x : Point} : x∈block N ↔ ∀ c, x c < N := by
  simp [block,Fintype.mem_piFinset]

lemma block_count (N : ℕ) : (block N).card = N^3 := by
  simp [block,Dim]

lemma slide_inj (a : Point) : Function.Injective (fun x : Point => x + a) := by
  intro x y h
  funext j
  exact Nat.add_right_cancel (congrFun h j)

lemma shell {N R : ℕ} (h : R ≤ N) :
    ((N:ℝ)+2*R)^3-(N:ℝ)^3 ≤ 3000*R*(N:ℝ)^2 := by
  have hh : (R:ℝ) ≤ N := by exact_mod_cast h
  have he := abs_pow_sub_pow_le ((N:ℝ)+2*R) (N:ℝ) 3
  rw [add_sub_cancel_left,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*R),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ N+2*R),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),
      max_eq_left (by linarith)] at he
  refine ((le_abs_self _).trans he).trans ?_
  calc
    _ ≤ 2*(R:ℝ)*3*(3*(N:ℝ))^2 := by norm_num;gcongr;linarith
    _ ≤ _ := by linarith [show 0 ≤ (R:ℝ)*N^2 by positivity]

lemma omission {N R : ℕ} (h : R ≤ N) (f : Point → ℝ) (hf : ∀ x, |f x| ≤ 1)
    {S : Finset Point} (hs : S ⊆ block (N+2*R)) (hc : S.card=N^3) :
    |∑ x∈block (N+2*R),f x - ∑ x∈S,f x| ≤ 3000*R*(N:ℝ)^2 := by
  rw [← sum_sdiff_eq_sub hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hf x).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset hs,
    Nat.cast_sub (card_le_card hs),block_count,hc]
  push_cast
  exact shell h

lemma shifted_block {N R : ℕ} (h : R ≤ N) (f : Point → ℝ) (hf : ∀ x, |f x| ≤ 1)
    {a : Point} (ha : ∀ i,a i ≤ R) :
    |∑ x∈block N,f x - ∑ x∈block N,f (x+a)| ≤ 6000*R*(N:ℝ)^2 := by
  have hs : (block N).image (fun x : Point => x + a) ⊆ block (N+2*R) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    apply block_mem.mpr
    intro c
    have := block_mem.mp hy c
    change y c+a c < _
    have := ha c
    omega
  have hc : ((block N).image (fun x : Point => x + a)).card=N^3 :=
    (card_image_of_injective _ (slide_inj a)).trans (block_count N)
  have he := omission h f hf hs hc
  rw [sum_image (slide_inj a).injOn] at he
  have h₁ := omission h f hf (show block N ⊆ block (N+2*R) from
    fun _ hx => block_mem.mpr fun _ => lt_of_lt_of_le (block_mem.mp hx _) (by omega)) (block_count N)
  exact (abs_sub_le _ (∑ x∈block (N+2*R), f x) _).trans (by
    rw [abs_sub_comm _ (∑ x∈block (N+2*R), f x)]
    linarith)

def residue (p : ℕ) (x : Point) : Vec p := fun i => (x i:ZMod p)
def liftV {p : ℕ} (x : Vec p) : Point := fun i => (x i).val
def move (a : ℕ) {p : ℕ} (v : Vec p) : Point := fun i => a*(v i).val

lemma residue_move (p d : ℕ) [NeZero p] (x : Point) (v : Vec p) :
    residue p (x+move d v) = residue p x + (d:ZMod p) • v := by
  funext i
  simp [residue,move]

lemma residue_dvd {p d : ℕ} (h : p ∣ d) (x : Point) {q : ℕ} (v : Vec q) :
    residue p (x+move d v) = residue p x := by
  have hd : (d:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  funext i
  simp [residue,move,hd]

lemma move_le [NeZero p] (v : Vec p) (d : ℕ) (i : Dim) :
    move d v i ≤ d*p := Nat.mul_le_mul_left d (ZMod.val_lt _).le

lemma vec_card (p : ℕ) [NeZero p] : Fintype.card (Vec p) = p^3 := by
  simp [Vec,Dim,ZMod.card]

#print axioms shifted_block
end
end Barycenter.RowEight

namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


def Period (d : ℕ) (A : Point → ℝ) :=
  ∀ (x : Point) (q : ℕ) (v : Vec q), A (x+move d v) = A x
def rim (N R : ℕ) := 6000*(R:ℝ)*N^2

lemma rim_pos (N R : ℕ) : 0 ≤ rim N R := by unfold rim;positivity

lemma permute [Fact p.Prime] (hd : ¬p∣d) (x : Point) (f : Vec p → ℝ) :
    ∑ v : Vec p,f (residue p (x+move d v)) = ∑ v : Vec p,f v := by
  let g : Vec p → Vec p := fun v => residue p x + (d:ZMod p) • v
  have hn : (d:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hd
  have hi : Function.Injective g := by
    intro v w h
    exact smul_right_injective _ hn (add_left_cancel h)
  have hb : Function.Bijective g := ⟨hi,Finite.surjective_of_injective hi⟩
  simp_rw [residue_move]
  exact Equiv.sum_comp (Equiv.ofBijective g hb) f

lemma average_out [Fact p.Prime] {A : Point → ℝ} {f : Vec p → ℝ} {a : ℝ}
    (hd : ¬p∣d) (hper : Period d A) (ha : ∀ x, |A x| ≤ 1)
    (hf : ∀ v, |f v| ≤ 1) (hmean : ∑ v,f v = (p:ℝ)^3 * a)
    (hs : d*p ≤ R) (hr : R ≤ N) :
    ∑ x∈block N,A x * f (residue p x) ≤ a * (∑ x∈block N,A x) + rim N R := by
  let F := fun x : Point => A x * f (residue p x)
  have hb (x : Point) : |F x| ≤ 1 := by
    unfold F
    rw [abs_mul]
    exact (mul_le_mul (ha x) (hf _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hh (v : Vec p) :
      ∑ x∈block N,F x ≤ (∑ x∈block N,F (x+move d v)) + rim N R := by
    have h := (abs_le.mp (shifted_block hr F hb (a:=move d v)
      (fun i => (move_le v d i).trans hs))).2
    exact sub_le_iff_le_add'.mp h
  have he (x : Point) (_ : x∈block N) :
      ∑ v : Vec p,F (x+move d v) = (p:ℝ)^3 * (a * A x) := by
    unfold F
    simp_rw [hper x p,← mul_sum,permute hd x f,hmean]
    ring
  have hw := sum_le_sum (s:=univ) fun v _ => hh v
  rw [sum_const,nsmul_eq_mul,card_univ,vec_card,Nat.cast_pow,sum_add_distrib,
      sum_const,nsmul_eq_mul,card_univ,vec_card,Nat.cast_pow,sum_comm,sum_congr rfl he,
      ← mul_sum,← mul_sum,← mul_add] at hw
  have hp : p.Prime := Fact.out
  have h0 := hp.pos
  exact le_of_mul_le_mul_left hw (by positivity : 0 < (p:ℝ)^3)

#print axioms average_out
end
end Barycenter.RowEight

