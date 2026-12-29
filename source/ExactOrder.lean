-- Partial result on the total number of admissible 3 + P₂ labels over actual parents.
-- The six-form upper sieve adapts MeetShift, MeetPeriod, FourTest, FourForms, FourValues
-- and FourRows in ../barycenter-overlap. The lower bound uses ../barycenter-p2rows/P2Rows.lean.
import P2Rows

-- SixPeriod
-- Reuse of MeetShift and MeetPeriod from ../barycenter-overlap.
/- The boundary comparison follows the six-coordinate argument in
   Barycenter.Cube.shifted_block, with arbitrary translations here. -/
namespace Barycenter.MTBox
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

abbrev Dim := Fin 6
abbrev Point := Dim → ℕ
abbrev Vec (p : ℕ) := Dim → ZMod p

def block (N : ℕ) : Finset Point := Fintype.piFinset fun _ => range N

lemma block_mem {N : ℕ} {x : Point} : x∈block N ↔ ∀ c, x c < N := by
  simp [block,Fintype.mem_piFinset]

lemma block_count (N : ℕ) : (block N).card = N^6 := by
  simp [block,Dim]

lemma slide_inj (a : Point) : Function.Injective (fun x : Point => x + a) := by
  intro x y h
  funext j
  exact Nat.add_right_cancel (congrFun h j)

lemma shell {N R : ℕ} (h : R ≤ N) :
    ((N:ℝ)+2*R)^6-(N:ℝ)^6 ≤ 3000*R*(N:ℝ)^5 := by
  have hh : (R:ℝ) ≤ N := by exact_mod_cast h
  have he := abs_pow_sub_pow_le ((N:ℝ)+2*R) (N:ℝ) 6
  rw [add_sub_cancel_left,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*R),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ N+2*R),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),
      max_eq_left (by linarith)] at he
  refine ((le_abs_self _).trans he).trans ?_
  calc
    _ ≤ 2*(R:ℝ)*6*(3*(N:ℝ))^5 := by norm_num;gcongr;linarith
    _ ≤ _ := by linarith [show 0 ≤ (R:ℝ)*N^5 by positivity]

lemma omission {N R : ℕ} (h : R ≤ N) (f : Point → ℝ) (hf : ∀ x, |f x| ≤ 1)
    {S : Finset Point} (hs : S ⊆ block (N+2*R)) (hc : S.card=N^6) :
    |∑ x∈block (N+2*R),f x - ∑ x∈S,f x| ≤ 3000*R*(N:ℝ)^5 := by
  rw [← sum_sdiff_eq_sub hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hf x).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset hs,
    Nat.cast_sub (card_le_card hs),block_count,hc]
  push_cast
  exact shell h

lemma shifted_block {N R : ℕ} (h : R ≤ N) (f : Point → ℝ) (hf : ∀ x, |f x| ≤ 1)
    {a : Point} (ha : ∀ i,a i ≤ R) :
    |∑ x∈block N,f x - ∑ x∈block N,f (x+a)| ≤ 6000*R*(N:ℝ)^5 := by
  have hs : (block N).image (fun x : Point => x + a) ⊆ block (N+2*R) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    apply block_mem.mpr
    intro c
    have := block_mem.mp hy c
    change y c+a c < _
    have := ha c
    omega
  have hc : ((block N).image (fun x : Point => x + a)).card=N^6 :=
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

lemma vec_card (p : ℕ) [NeZero p] : Fintype.card (Vec p) = p^6 := by
  simp [Vec,Dim,ZMod.card]

#print axioms shifted_block
end
end Barycenter.MTBox


namespace Barycenter.MTBox
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


def Period (d : ℕ) (A : Point → ℝ) :=
  ∀ (x : Point) (q : ℕ) (v : Vec q), A (x+move d v) = A x
def rim (N R : ℕ) := 6000*(R:ℝ)*N^5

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
    (hf : ∀ v, |f v| ≤ 1) (hmean : ∑ v,f v = (p:ℝ)^6 * a)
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
      ∑ v : Vec p,F (x+move d v) = (p:ℝ)^6 * (a * A x) := by
    unfold F
    simp_rw [hper x p,← mul_sum,permute hd x f,hmean]
    ring
  have hw := sum_le_sum (s:=univ) fun v _ => hh v
  rw [sum_const,nsmul_eq_mul,card_univ,vec_card,Nat.cast_pow,sum_add_distrib,
      sum_const,nsmul_eq_mul,card_univ,vec_card,Nat.cast_pow,sum_comm,sum_congr rfl he,
      ← mul_sum,← mul_sum,← mul_add] at hw
  have hp : p.Prime := Fact.out
  have h0 := hp.pos
  exact le_of_mul_le_mul_left hw (by positivity : 0 < (p:ℝ)^6)

#print axioms average_out
end
end Barycenter.MTBox


-- SixTest
/- Six zero tests on the same six-dimensional box. Generated from the general
   proof blocks of the eighteen-condition estimate, with six tests instead. -/
namespace Barycenter.Sextet
open Finset Filter Real Barycenter.MTBox
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

abbrev SetP := Finset ℕ
abbrev Local := ∀ p : ℕ, Vec p → ℝ

def valid (P : SetP) := ∀ p∈P, p.Prime ∧ 18 ≤ p
def level (P : SetP) := ∏ p∈P,p
def coefficient (P : SetP) : ℝ := 6^P.card
def charge (P : SetP) : ℝ := ∏ p∈P,6/(p:ℝ)
def variance (p : ℕ) : ℝ := ((p:ℝ) - 1)/(6*(p:ℝ)^2)
def wave (f : Local) (P : SetP) (x : Point) := ∏ p∈P, f p (residue p x)

structure Centered (f : Local) : Prop where
  bounded : ∀ p : ℕ, p.Prime → 18 ≤ p → ∀ v : Vec p, |f p v| ≤ 1
  mean : ∀ (p : ℕ) [Fact p.Prime],18 ≤ p → ∑ v,f p v = 0
  second : ∀ (p : ℕ) [Fact p.Prime],18 ≤ p → ∑ v,(f p v)^2 = (p:ℝ)^6 * variance p

variable {P S T : SetP} {f : Local}
lemma valid.sub (hp : valid P) (hs : S ⊆ P) : valid S := fun i hi => hp i (hs hi)

lemma level_pos (hs : valid S) : 0 < level S :=
  prod_pos fun p hp => (hs p hp).1.pos
lemma level_dvd (hp : p∈S) : p∣level S := dvd_prod_of_mem _ hp
lemma level_factors (hs : valid S) : (level S).primeFactors = S :=
  Nat.primeFactors_prod (fun p hp => (hs p hp).1)
lemma level_ndvd (hs : valid S) (hp : p.Prime) (hn : p∉S) : ¬ p∣level S := by
  intro hd
  have hh := Nat.mem_primeFactors.mpr ⟨hp,hd,(level_pos hs).ne'⟩
  rw [level_factors hs] at hh
  exact hn hh

lemma coefficient_le (hs : valid S) : coefficient S ≤ (level S:ℝ) := by
  unfold coefficient level
  have hh : (6:ℕ)^S.card ≤ ∏ p∈S,p := by
    rw [← prod_const]
    exact Finset.prod_le_prod fun i hi => (by decide : 6 ≤ 18).trans (hs i hi).2
  exact_mod_cast hh

lemma level_card (hs : valid S) : S.card ≤ level S := by
  have hu : S ⊆ Icc 1 (level S) := by
    intro i hi
    exact mem_Icc.mpr ⟨(hs i hi).1.pos,Nat.le_of_dvd (level_pos hs) (level_dvd hi)⟩
  simpa using card_le_card hu

lemma wave_abs (hf : Centered f) (hs : valid S) (x : Point) : |wave f S x| ≤ 1 := by
  rw [wave,abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i hi =>
    hf.bounded i (hs i hi).1 (hs i hi).2 _)).trans_eq prod_const_one

lemma wave_per (hd : level S ∣ d) : Period d (wave f S) := by
  intro x q v
  refine prod_congr rfl fun i hi => ?_
  rw [residue_dvd (dvd_trans (level_dvd hi) hd)]

lemma prod_per {A B : Point → ℝ} (ha : Period d A) (hb : Period d B) :
    Period d (fun x => A x*B x) := by
  intro x q v
  dsimp only
  rw [ha x q v,hb x q v]

lemma cancel {p : ℕ} (hf : Centered f) (hs : valid S) (ht : valid T)
    (hp : p.Prime) (ha : 18 ≤ p) (hb : p∉S) (hc : p∉T)
    (hl : level S*level T*p ≤ R) (hr : R ≤ N) :
    ∑ x∈block N,wave f (insert p S) x*wave f T x ≤ rim N R := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : ¬p∣level S*level T :=
    fun h => (hp.dvd_mul.mp h).elim (level_ndvd hs hp hb) (level_ndvd ht hp hc)
  let A := fun x => wave f S x * wave f T x
  have hA : Period (level S*level T) A :=
    prod_per (wave_per (dvd_mul_right _ _)) (wave_per (dvd_mul_left _ _))
  have hB (x : Point) : |A x| ≤ 1 := by
    unfold A
    rw [abs_mul]
    exact (mul_le_mul (wave_abs hf hs _) (wave_abs hf ht _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have he : ∑ v,f p v = (p:ℝ)^6 * 0 := by rw [hf.mean p ha,mul_zero]
  have hu := average_out hd hA hB (hf.bounded p hp ha) he hl hr
  rw [zero_mul,zero_add] at hu
  refine le_trans ?_ hu
  refine le_of_eq (sum_congr rfl fun x _ => ?_)
  unfold A wave
  rw [prod_insert hb]
  ring

#print axioms cancel
end
end Barycenter.Sextet
namespace Barycenter.Sextet
open Finset Filter Real Barycenter.MTBox
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {P S T : SetP} {f : Local}

lemma variance_bounds (hp : 18 ≤ p) :
    0 ≤ variance p ∧ variance p ≤ 1 ∧ (6:ℝ)^2 * variance p ≤ 6/(p:ℝ) := by
  have hh : (6:ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
  have ht : 0 < (p:ℝ) := by linarith
  unfold variance
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  field_simp
  linarith

lemma squares (hf : Centered f) (hs : valid S) (hl : level S ≤ R) (hr : R ≤ N) :
    ∑ x∈block N,(wave f S x)^2 ≤
      (N:ℝ)^6 * (∏ p∈S,variance p) + (S.card:ℝ) * rim N R := by
  induction S using Finset.induction_on with
  | empty => simp [wave,block_count]
  | @insert p S hp ih =>
    obtain ⟨hp',ha⟩ := hs p (mem_insert_self _ _)
    let _ : Fact p.Prime := ⟨hp'⟩
    have hs' := hs.sub (subset_insert _ _)
    have h₁ : level S * p ≤ R := by simpa only [level,prod_insert hp,mul_comm p] using hl
    have h₂ : level S ≤ R := (Nat.le_mul_of_pos_right _ hp'.pos).trans h₁
    have h₃ := ih hs' h₂
    let A := fun x => (wave f S x)^2
    have hper : Period (level S) A := by
      intro x q v
      unfold A
      rw [wave_per (dvd_refl (level S)) x q v]
    have hb (x : Point) : |A x| ≤ 1 := by
      rw [show A x=(wave f S x)^2 from rfl,abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (wave_abs hf hs' _)
    have hg (v : Vec p) : |(f p v)^2| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hf.bounded p hp' ha _)
    have he := average_out (level_ndvd hs' hp' hp) hper hb hg (hf.second p ha) h₁ hr
    have hh : ∑ x∈block N,(wave f (insert p S) x)^2 =
        ∑ x∈block N,A x * (f p (residue p x))^2 := by
      refine sum_congr rfl fun x _ => ?_
      unfold A wave
      rw [prod_insert hp,mul_pow,mul_comm]
    rw [hh,prod_insert hp,card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one]
    have hv := variance_bounds ha
    refine he.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h₃ hv.1) _).trans ?_)
    have ht := mul_le_of_le_one_left
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) (rim_pos N R)) hv.2.1
    linarith only [ht]

lemma distinct_one (hf : Centered f) (hs : valid S) (ht : valid T)
    (hne : ¬ S ⊆ T) (hl : level S * level T ≤ R) (hr : R ≤ N) :
    ∑ x∈block N,wave f S x * wave f T x ≤ rim N R := by
  obtain ⟨p,hp,hn⟩ := not_subset.mp hne
  have he : level S = p * level (S.erase p) := (mul_prod_erase S (fun i => i) hp).symm
  have hl' : level (S.erase p) * level T * p ≤ R := by
    rw [mul_comm _ p,← mul_assoc,← he]
    exact hl
  have hu := cancel hf (hs.sub (erase_subset _ _)) ht (hs p hp).1
    (hs p hp).2 (notMem_erase _ _) hn hl' hr
  rwa [insert_erase hp] at hu

lemma distinct (hf : Centered f) (hs : valid S) (ht : valid T)
    (hne : S ≠ T) (hl : level S * level T ≤ R) (hr : R ≤ N) :
    ∑ x∈block N,wave f S x * wave f T x ≤ rim N R := by
  by_cases hx : S ⊆ T
  · have hy : ¬ T ⊆ S := fun h => hne (Subset.antisymm hx h)
    rw [mul_comm] at hl
    simpa only [mul_comm (wave f S _) (wave f T _)] using distinct_one hf ht hs hy hl hr
  exact distinct_one hf hs ht hx hl hr

#print axioms squares
#print axioms distinct
end
end Barycenter.Sextet
namespace Barycenter.Sextet
open Finset Filter Real Barycenter.MTBox
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {P S T : SetP} {f : Local}

def tested (P : SetP) (D : ℕ) := P.powerset.filter fun S => level S ≤ D
def gain (P : SetP) (D : ℕ) := ∑ S∈tested P D,charge S
def score (f : Local) (P : SetP) (D : ℕ) (x : Point) :=
  ∑ S∈tested P D,coefficient S * wave f S x
def survives (f : Local) (P : SetP) (x : Point) :=
  ∀ p∈P, f p (residue p x) = 1/(p:ℝ)
def spill (N D : ℕ) := (D:ℝ)^3 * rim N (D^2)
variable {D : ℕ}

lemma tested_info (hp : valid P) (hs : S∈tested P D) : valid S ∧ level S ≤ D :=
  ⟨hp.sub (mem_powerset.mp (mem_filter.mp hs).1),(mem_filter.mp hs).2⟩
lemma tested_count (hp : valid P) (D : ℕ) : (tested P D).card ≤ D := by
  have hh : Set.MapsTo level (tested P D) (Icc 1 D) := by
    intro S hs
    have h := tested_info hp hs
    exact mem_Icc.mpr ⟨level_pos h.1,h.2⟩
  have hi : Set.InjOn level (tested P D) := by
    intro S hS T hT he
    rw [← level_factors (tested_info hp hS).1,he,level_factors (tested_info hp hT).1]
  simpa using card_le_card_of_injOn level hh hi

lemma charge_pos (S : SetP) : 0 ≤ charge S := prod_nonneg fun _ _ => by positivity
lemma coef_pos (S : SetP) : 0 ≤ coefficient S := by unfold coefficient; positivity

lemma exact_score {x : Point} (h : survives f P x) (D : ℕ) :
    score f P D x = gain P D := by
  refine sum_congr rfl fun S hs => ?_
  have hh := mem_powerset.mp (mem_filter.mp hs).1
  rw [coefficient,← prod_const,wave,← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  rw [h i (hh hi),← mul_div_assoc,mul_one]

lemma local_cost (hs : valid S) :
    coefficient S ^ 2 * (∏ p∈S,variance p) ≤ charge S := by
  rw [coefficient,← prod_const,← prod_pow,← prod_mul_distrib]
  exact prod_le_prod₀ (fun p hp => mul_nonneg (sq_nonneg _) (variance_bounds (hs p hp).2).1)
    (fun p hp => (variance_bounds (hs p hp).2).2.2)

lemma one_pair (hf : Centered f) (hp : valid P)
    (hs : S∈tested P D) (ht : T∈tested P D) (hD : 1 ≤ D) (hn : D^2 ≤ N) :
    ∑ x∈block N, coefficient S * wave f S x * (coefficient T * wave f T x) ≤
      (if S=T then (N:ℝ)^6 * charge S else 0) + spill N D := by
  obtain ⟨hs',hsD⟩ := tested_info hp hs
  obtain ⟨ht',htD⟩ := tested_info hp ht
  have cs := (coefficient_le hs').trans (Nat.cast_le.mpr hsD)
  have ct := (coefficient_le ht').trans (Nat.cast_le.mpr htD)
  have hc := coef_pos S
  have hd := coef_pos T
  have hz := rim_pos N (D^2)
  have hu : coefficient S * coefficient T ≤ (D:ℝ)^2 :=
    (mul_le_mul cs ct hd (Nat.cast_nonneg _)).trans_eq (sq _).symm
  simp_rw [mul_mul_mul_comm (coefficient S) _ (coefficient T),← mul_sum]
  by_cases he : S=T
  · subst T
    simp only [ite_true,← sq]
    have hq := squares hf hs' (hsD.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)) hn
    refine (mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (local_cost hs') (by positivity)
    have hl : (S.card:ℝ) ≤ D := by exact_mod_cast (level_card hs').trans hsD
    rw [← mul_assoc,spill,pow_succ (D:ℝ) 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hc cs _)
      hl (Nat.cast_nonneg _) (by positivity)) hz
  rw [ite_eq_right he, zero_add,spill]
  have hR : level S * level T ≤ D^2 := by rw [sq];exact Nat.mul_le_mul hsD htD
  refine (mul_le_mul_of_nonneg_left (distinct hf hs' ht' he hR hn) (mul_nonneg hc hd)).trans ?_
  exact mul_le_mul_of_nonneg_right (hu.trans (pow_le_pow_right₀
    (by exact_mod_cast hD) (by decide : 2 ≤ 3))) hz

#print axioms one_pair
end
end Barycenter.Sextet
namespace Barycenter.Sextet
open Finset Filter Real Barycenter.MTBox
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {P S T : SetP} {f : Local} {D : ℕ}

lemma gain_one (P : SetP) (hD : 1 ≤ D) : 1 ≤ gain P D := by
  have hh : (∅ : SetP) ∈ tested P D := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by simpa [level] using hD⟩
  exact (show (1:ℝ)=charge ∅ by simp [charge]).trans_le
    (single_le_sum (f:=charge) (fun _ _ => charge_pos _) hh)

lemma total_cost (hf : Centered f) (hp : valid P) (hD : 1 ≤ D) (hn : D^2 ≤ N) :
    ∑ x∈block N,(score f P D x)^2 ≤ (N:ℝ)^6 * gain P D + 6000*(D:ℝ)^7*N^5 := by
  have hh := sum_le_sum fun S hs => sum_le_sum fun T ht => one_pair hf hp hs ht hD hn
  have he (S : SetP) (hs : S∈tested P D) :
      ∑ T∈tested P D, ((if S=T then (N:ℝ)^6 * charge S else 0) + spill N D) =
      (N:ℝ)^6 * charge S + (tested P D).card * spill N D := by
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left hs,sum_const,nsmul_eq_mul]
  simp only [score,sq,sum_mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext S
    rw [sum_comm]
  refine hh.trans ?_
  rw [sum_congr rfl he,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,← mul_assoc
    ((tested P D).card:ℝ),← sq]
  refine add_le_add le_rfl ?_
  have ht : ((tested P D).card:ℝ) ≤ D := by exact_mod_cast tested_count hp D
  have hv : 0 ≤ spill N D := mul_nonneg (by positivity) (rim_pos _ _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2) hv).trans_eq ?_
  rw [spill,rim,Nat.cast_pow]
  ring

theorem sieve_count {U : Finset Point} (hf : Centered f) (hp : valid P)
    (hD : 1 ≤ D) (hn : D^2 ≤ N) (hc : 6000*D^7 ≤ N)
    (hu : U ⊆ block N) (hs : ∀ x∈U,survives f P x) :
    U.card * gain P D ≤ 2*(N:ℝ)^6 := by
  have hg := gain_one P hD
  have he : U.card * (gain P D)^2 ≤ (N:ℝ)^6 * gain P D + 6000*(D:ℝ)^7*N^5 := by
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)).trans
      (total_cost hf hp hD hn))
    rw [← nsmul_eq_mul,← sum_const]
    exact le_of_eq (sum_congr rfl fun x hx => by rw [exact_score (hs x hx)])
  have ht : 6000*(D:ℝ)^7*N^5 ≤ (N:ℝ)^6 := by
    rw [pow_succ' (N:ℝ) 5]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0<gain P D by linarith)
  linarith only [he,ht,mul_le_mul_of_nonneg_left hg (show (0:ℝ)≤ (N:ℝ)^6 by positivity)]

#print axioms sieve_count
end
end Barycenter.Sextet
namespace Barycenter.Sextet
open Finset Filter Real Barycenter.MTBox
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {P S T : SetP} {D : ℕ}
def whole (P : SetP) := ∑ S∈P.powerset,charge S
def expense (P : SetP) := ∑ S∈P.powerset,charge S * log (level S)
def meanLog (P : SetP) := ∑ p∈P,log p / p

lemma whole_product (P : SetP) :
    whole P = ∏ p∈P,(1+6/(p:ℝ)) := by rw [prod_one_add];rfl
lemma whole_pos (P : SetP) : 0 < whole P := by
  rw [whole_product]
  exact prod_pos fun _ _ => by positivity
lemma meanLog_pos (P : SetP) : 0 ≤ meanLog P :=
  sum_nonneg fun _ _ => div_nonneg (log_natCast_nonneg _) (by positivity)

lemma expense_bound (hp : valid P) :
    expense P ≤ whole P * (6 * meanLog P) := by
  induction P using Finset.induction_on with
  | empty => simp [expense,level,meanLog]
  | @insert p P h ih =>
    have hs := hp.sub (subset_insert _ _)
    have hh := (hp p (mem_insert_self _ _)).1.pos
    have ht (S : SetP) (hS : S∈P.powerset) :
        charge (insert p S)*log (level (insert p S)) =
        6/(p:ℝ) * (log p * charge S + charge S * log (level S)) := by
      have hn : p∉S := fun h₁ => h (mem_powerset.mp hS h₁)
      have hl := level_pos (hs.sub (mem_powerset.mp hS))
      have he : level (insert p S) = p*level S := prod_insert hn
      rw [he,Nat.cast_mul,log_mul (by positivity) (by positivity),charge,prod_insert hn]
      unfold charge
      ring
    have he : expense (insert p P) =
        (1+6/(p:ℝ))*expense P + 6/(p:ℝ) * (log p * whole P) := by
      rw [expense,sum_powerset_insert h,sum_congr rfl ht,← mul_sum,sum_add_distrib,← mul_sum]
      unfold expense whole
      ring
    have hm : meanLog (insert p P) = log p/p + meanLog P := sum_insert h
    have hw : whole (insert p P) = (1+6/(p:ℝ))*whole P := by
      rw [whole_product,prod_insert h,whole_product]
    have hx := mul_le_mul_of_nonneg_left (ih hs) (show 0 ≤ 1+6/(p:ℝ) by positivity)
    rw [he,hm,hw]
    have hw' := whole_pos P
    have hl := log_natCast_nonneg p
    have hv : 0 ≤ 6/(p:ℝ)*(6/(p:ℝ))*(log p*whole P) := by positivity
    simp only [div_eq_mul_inv] at hx hv ⊢
    linarith only [hx,hv]

lemma clip_gain (hp : valid P) (hd : 1 < D)
    (h : 12*meanLog P ≤ log D) : whole P ≤ 2 * gain P D := by
  have hh (S : SetP) (_ : S∈P.powerset) :
      charge S * log D ≤ (if level S ≤ D then charge S else 0) * log D +
        charge S * log (level S) := by
    by_cases hl : level S ≤ D
    · rw [ite_eq_left hl]
      exact le_add_of_nonneg_right (mul_nonneg (charge_pos _) (log_natCast_nonneg _))
    rw [ite_eq_right hl,zero_mul,zero_add]
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (Nat.cast_le.mpr (le_of_not_ge hl))) (charge_pos _)
  have he := sum_le_sum hh
  rw [← sum_mul,sum_add_distrib,← sum_mul,← sum_filter] at he
  change whole P * log D ≤ gain P D * log D + expense P at he
  apply le_of_mul_le_mul_right _ (log_pos (by exact_mod_cast hd : (1:ℝ)<D))
  linarith only [he,expense_bound hp,mul_le_mul_of_nonneg_left h (whole_pos P).le]

#print axioms clip_gain
end
end Barycenter.Sextet
namespace Barycenter.Sextet
open Finset Filter Real Barycenter.MTBox
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open AnalyticNumberTheory.PrimeDistribution

def sievers (z : ℕ) := z.primesLE \ (17:ℕ).primesLE
lemma sievers_valid (z : ℕ) : valid (sievers z) := by
  intro p hp
  obtain ⟨hp,ha⟩ := mem_sdiff.mp hp
  have hh := (Nat.mem_primesLE.mp hp).2
  exact ⟨hh,Nat.lt_of_not_ge (fun h => ha (Nat.mem_primesLE.mpr ⟨h,hh⟩))⟩

lemma small_expense : ∀ᶠ z : ℕ in atTop, 12*meanLog (sievers z) ≤ log ((z^72:ℕ):ℝ) := by
  have hu := mertens_first_theorem_tendsto.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hu.eventually_lt_const (show (1:ℝ)<2 by norm_num),eventually_ge_atTop (2:ℕ)]
    with z h hz
  change (∑ p∈Nat.primesLE ⌊(z:ℝ)⌋₊,log p / p)/ log z < 2 at h
  rw [Nat.floor_natCast,div_lt_iff₀ (log_pos (by exact_mod_cast (show 1<z by omega) : (1:ℝ)<z))] at h
  have hs : meanLog (sievers z) ≤ ∑ p∈Nat.primesLE z,log p / p :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ =>
      div_nonneg (log_natCast_nonneg _) (by positivity)
  rw [Nat.cast_pow,log_pow]
  push_cast
  linarith [log_natCast_nonneg z]

lemma single_log (p : ℕ) :
    6*(p:ℝ)⁻¹ - 36*((p:ℝ)^2)⁻¹ ≤ log (1+6/(p:ℝ)) := by
  let a := 6/(p:ℝ)
  have h₀ : 0 ≤ a := by unfold a;positivity
  have ht : 0 < 1+a := by positivity
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos ht)
  rw [show 6*(p:ℝ)⁻¹ - 36*((p:ℝ)^2)⁻¹ = a-a^2 by unfold a;ring]
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ ht]
  nlinarith [show 0 ≤ a^3 by positivity]

def tailSum := ∑' p : ℕ, ((p:ℝ)^2)⁻¹
def startCost := ∑ p∈(17:ℕ).primesLE, (p:ℝ)⁻¹
def logLoss := 6*(startCost + 2*mertensOneBound - meisselMertensConstant) + 36*tailSum

lemma whole_log (hz : 17 ≤ z) (hl : 1 ≤ log z) :
    6*log (log z) - logLoss ≤ log (whole (sievers z)) := by
  have hs := Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide)
  have hh : ∑ p∈sievers z,((p:ℝ)^2)⁻¹ ≤ tailSum :=
    hs.sum_le_tsum (sievers z) (fun i _ => by positivity)
  have ht := (abs_le.mp (abs_mertens_two_sub_le (by exact_mod_cast (show 2 ≤ z by omega) :
      (2:ℝ) ≤ z))).1
  rw [Nat.floor_natCast] at ht
  have hk := div_le_self (by have := mertensOneBound_pos; positivity : 0 ≤ 2*mertensOneBound) hl
  have hi : ∑ p∈sievers z,(p:ℝ)⁻¹ = (∑ p∈z.primesLE,(p:ℝ)⁻¹) - startCost :=
    sum_sdiff_eq_sub (Nat.primesLE_mono hz)
  have he := sum_le_sum (s:=sievers z) (fun p _ => single_log p)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,hi] at he
  rw [whole_product,log_prod (fun p _ => by positivity)]
  unfold logLoss
  linarith only [he,hh,ht,hk]

theorem gain_bound : ∀ᶠ z : ℕ in atTop,
    (log z)^6 ≤ exp logLoss * (2*gain (sievers z) (z^72)) := by
  have hu := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [small_expense,hu.eventually_ge_atTop 1,eventually_ge_atTop (17:ℕ)]
    with z h hl hz
  change 1 ≤ log z at hl
  have hp : 0 < log z := by linarith
  have he : 6*log (log z) ≤ logLoss + log (whole (sievers z)) :=
    by linarith only [whole_log hz hl]
  have hh := Real.exp_le_exp.mpr he
  rw [exp_add,exp_log (whole_pos _),← show ((6:ℕ):ℝ)=6 by norm_num,
      exp_nat_mul,exp_log hp] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (clip_gain (sievers_valid z) (one_lt_pow₀ (by omega) (by decide : 72 ≠ 0)) h) (exp_pos _).le)

#print axioms gain_bound
end
end Barycenter.Sextet
namespace Barycenter.Sextet
open Finset Filter Real Barycenter.MTBox
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


lemma root_pick (M : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ z : ℕ, M ≤ z ∧ 6000 ≤ z ∧ z^600 ≤ t ∧ t < (z+1)^600 := by
  let V := M + 6000
  filter_upwards [eventually_ge_atTop (V^600)] with t ht
  have hv : 6000 ≤ V := by unfold V; omega
  have hex : ∃ i : ℕ, t < (i+V)^600 := by
    refine ⟨t, (by omega : t<t+V).trans_le ?_⟩
    exact Nat.le_self_pow (by decide) _
  have he := Nat.find_spec hex
  have hh : ∀ j < Nat.find hex, ¬ t < (j+V)^600 := fun j hj => Nat.find_min hex hj
  change t < (Nat.find hex+V)^600 at he
  generalize Nat.find hex = i at he hh
  cases i with
  | zero => rw [zero_add] at he;exact False.elim (he.not_ge ht)
  | succ i =>
    rw [show i+1+V=i+V+1 by omega] at he
    have ha : V ≤ i+V := Nat.le_add_left _ _
    exact ⟨i+V,(Nat.le_add_right M 6000).trans ha,hv.trans ha,le_of_not_gt (hh i (Nat.lt_succ_self i)),he⟩

def major := (1200:ℝ)^6 * exp logLoss * 4 * 48^6

lemma major_pos : 0 < major := by unfold major; positivity

theorem system_bound :
    ∀ᶠ t : ℕ in atTop, ∃ z : ℕ, 6000 ≤ z ∧ z^600 ≤ t ∧
      ∀ {f : Local} {U : Finset Point}, Centered f → U ⊆ block (48*t) →
      (∀ x∈U,survives f (sievers z) x) →
      U.card * (log t)^6 ≤ major * (t:ℝ)^6 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp gain_bound
  filter_upwards [root_pick M] with t ht
  obtain ⟨z,hz,hb,hl,hu⟩ := ht
  have h0 : 0 < z := by omega
  have hzt : z ≤ t := (Nat.le_self_pow (by decide : 600 ≠ 0) _).trans hl
  have ht : 0 < t := h0.trans_le hzt
  have hh : 6000*(z^72)^7 ≤ 48*t := by
    refine le_trans ?_ (hl.trans (show t ≤ 48*t by omega))
    refine (Nat.mul_le_mul_right _ hb).trans ?_
    rw [← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right h0 (by decide)
  have hq : (z^72)^2 ≤ 48*t := by
    refine (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 7)).trans ?_
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<6000)).trans hh
  have hlog : log t ≤ 1200 * log z := by
    have hs : (t:ℝ) ≤ (z:ℝ)^1200 := by
      have he : t ≤ z^1200 := by
        rw [show 1200=2*600 from rfl,pow_mul]
        exact hu.le.trans (Nat.pow_le_pow_left (by nlinarith : z+1 ≤ z^2) _)
      exact_mod_cast he
    have hv := log_le_log (by positivity) hs
    rwa [log_pow,show ((1200:ℕ):ℝ) = 1200 by norm_num] at hv
  refine ⟨z,hb,hl,?_⟩
  intro f U hf hu hs
  have hc := sieve_count hf (sievers_valid z) (one_le_pow₀ (n:=72) h0) hq hh hu hs
  have hw := hM z hz
  have he := (pow_le_pow_left₀ (log_natCast_nonneg t) hlog 6).trans
    ((mul_pow (1200:ℝ) (log z) 6).le.trans
      (mul_le_mul_of_nonneg_left hw (by positivity)))
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) U.card)).trans ?_
  push_cast at hc
  unfold major
  have hE : 0 ≤ 2*1200^6*exp logLoss := by positivity
  linarith only [mul_le_mul_of_nonneg_left hc hE]

#print axioms system_bound
end
end Barycenter.Sextet


-- SixForms
namespace Barycenter.Sextet
open Finset Filter Real Barycenter.MTBox
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


abbrev Label := Fin 6
def slope {K : Type} [CommRing K] (i : Label) (x : Dim → K) : K :=
  if i=0 then x 1 else if i=1 then x 0-x 1 else if i=2 then x 2 else
  if i=3 then 2*x 0-x 2 else if i=4 then 4*x 1-x 2 else 2*x 0-4*x 1+x 2

def shift {K : Type} [CommRing K] (e : ℕ × ℕ) (i : Label) : K :=
  if i=3 then 2*(e.1:K) else if i=4 then 2*(e.1:K)+2*(e.2:K)-6
  else if i=5 then 6-2*(e.2:K) else 0

def form (e : ℕ × ℕ) (i : Label) (v : Vec p) : ZMod p := slope i v + shift e i
def axisV (i : Dim) : Dim → ℤ := fun k => if k=i then 1 else 0
def minor0 (i j : Label) (a b : Dim) :=
  slope i (axisV a)*slope j (axisV b) - slope i (axisV b)*slope j (axisV a)
def span2 (i j : Label) : Dim × Dim :=
  if minor0 i j 0 1 ≠ 0 then (0,1) else if minor0 i j 0 2 ≠ 0 then (0,2) else (1,2)

def witness (i j : Label) : Dim → ℤ :=
  let c := span2 i j
  fun k => slope j (axisV c.2) * axisV c.1 k - slope j (axisV c.1) * axisV c.2 k

lemma label_card : Fintype.card Label = 6 := by simp [Label]

lemma slope_add {K : Type} [CommRing K] (i : Label) (x y : Dim → K) (c : K) :
    slope i (x+c • y) = slope i x + c * slope i y := by
  unfold slope
  split_ifs <;> simp <;> ring

lemma slope_of_int (p : ℕ) (i : Label) (v : Dim → ℤ) :
    slope i (fun k => (v k:ZMod p)) = ((slope i v:ℤ):ZMod p) := by
  unfold slope
  split_ifs <;> simp

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4800000 in
lemma checked_minors : ∀ i j : Label, i ≠ j →
    slope j (witness i j) = 0 ∧ (slope i (witness i j)).natAbs ∈ Finset.Icc 1 16 := by
  decide +kernel

lemma independent (hp : 18 ≤ p) {i j : Label} (h : i≠j) :
    ∃ v : Vec p, slope i v ≠ 0 ∧ slope j v = 0 := by
  obtain ⟨ha,hb⟩ := checked_minors i j h
  obtain ⟨hc,hd⟩ := mem_Icc.mp hb
  refine ⟨fun k => (witness i j k:ZMod p),?_⟩
  rw [slope_of_int,slope_of_int,ha,Int.cast_zero]
  refine ⟨?_,rfl⟩
  intro he
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  have hm := Int.natAbs_dvd_natAbs.mpr hh
  rw [Int.natAbs_natCast] at hm
  have := Nat.le_of_dvd hc hm
  omega

lemma active (hp : 18 ≤ p) (i : Label) :
    ∃ v : Vec p, slope i v ≠ 0 := by
  let a : Label := 0
  let b : Label := 1
  by_cases h : i=a
  · obtain ⟨v,hv,_⟩ := independent hp (show i≠b by rw [h];decide)
    exact ⟨v,hv⟩
  obtain ⟨v,hv,_⟩ := independent hp h
  exact ⟨v,hv⟩

#print axioms checked_minors
#print axioms independent
end
end Barycenter.Sextet

namespace Barycenter.Sextet
open Finset Filter Real Barycenter.MTBox
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable [Fact p.Prime] {i j : Label}

def bump (e : ℕ × ℕ) (i : Label) {p : ℕ} (x : Vec p) : ℝ :=
  1/(p:ℝ) - if form e i x = 0 then 1 else 0

lemma bump_le (e : ℕ × ℕ) (i : Label) (x : Vec p) : |bump e i x| ≤ 1 := by
  have h : p.Prime := Fact.out
  have hp : (1:ℝ) ≤ p := by exact_mod_cast h.pos
  have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hp
  have ht : 0 ≤ 1/(p:ℝ) := by positivity
  unfold bump
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma form_step (e : ℕ × ℕ) (i : Label) (x v : Vec p) (u : ZMod p) :
    form e i (x+u • v) = form e i x + u*slope i v := by
  rw [form,form,slope_add]
  ring

lemma bump_sum (e : ℕ × ℕ) (x v : Vec p) (h : slope i v ≠ 0) :
    ∑ u : ZMod p, bump e i (x+u • v) = 0 := by
  have he (u : ZMod p) :
      form e i (x+u • v) = 0 ↔ u = (-form e i x)/slope i v := by
    rw [form_step,eq_div_iff h,add_eq_zero_iff_neg_eq,eq_comm]
  simp only [bump,he,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul]
  have hp := (Fact.out : p.Prime).pos
  field_simp
  ring

lemma bump_zero (e : ℕ × ℕ) {v : Vec p} (h : slope i v ≠ 0)
    (A : Vec p → ℝ) (ha : ∀ (x : Vec p) (u : ZMod p), A (x+u • v) = A x) :
    ∑ x : Vec p, bump e i x * A x = 0 := by
  let g := fun x : Vec p => bump e i x * A x
  have he (u : ZMod p) (_ : u∈univ) :
      ∑ x : Vec p,g (x+u • v) = ∑ x : Vec p,g x :=
    Equiv.sum_comp (Equiv.addRight (u • v)) g
  have hh := sum_congr rfl he
  rw [sum_comm,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hh
  have hl (x : Vec p) (_ : x∈univ) : ∑ u : ZMod p,g (x+u • v) = 0 := by
    unfold g
    simp_rw [ha,← sum_mul,bump_sum e x v h,zero_mul]
  rw [sum_congr rfl hl,sum_const_zero] at hh
  have hp := (Fact.out : p.Prime).pos
  exact (mul_eq_zero.mp hh.symm).resolve_left (by positivity)

lemma bump_mean (hp : 18 ≤ p) (i : Label) (e : ℕ × ℕ) :
    ∑ x : Vec p, bump e i x = 0 := by
  obtain ⟨v,hv⟩ := active hp i
  simpa only [mul_one] using bump_zero e hv (fun _ => 1) (fun _ _ => rfl)

lemma bump_off (hp : 18 ≤ p) (h : i ≠ j) (e : ℕ × ℕ) :
    ∑ x : Vec p,bump e i x * bump e j x = 0 := by
  obtain ⟨v,hv,hw⟩ := independent hp h
  exact bump_zero e hv (bump e j) (fun x u => by simp [bump,form_step,hw])

#print axioms bump_off
end
end Barycenter.Sextet


-- SixValues
namespace Barycenter.Sextet
open Finset Filter Real Barycenter.MTBox
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable [Fact p.Prime]

lemma bump_diag (hp : 18 ≤ p) (i : Label) (e : ℕ × ℕ) :
    ∑ x : Vec p,bump e i x * bump e i x = (p:ℝ)^6 * (1/(p:ℝ)-(1/(p:ℝ))^2) := by
  have h (x : Vec p) : bump e i x * bump e i x =
      (2/(p:ℝ)-1)*bump e i x + (1/(p:ℝ)-(1/(p:ℝ))^2) := by
    unfold bump
    split <;> ring
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,bump_mean hp,mul_zero,zero_add,sum_const,nsmul_eq_mul,
    card_univ,vec_card,Nat.cast_pow]

lemma bump_square (hp : 18 ≤ p) (e : ℕ × ℕ) :
    ∑ x : Vec p,(∑ i : Label,bump e i x)^2 =
      (6:ℝ) * ((p:ℝ)^6 * (1/(p:ℝ)-(1/(p:ℝ))^2)) := by
  have h (i : Label) (_ : i∈univ) :
      ∑ j : Label,∑ x : Vec p, bump e i x*bump e j x =
      (p:ℝ)^6 * (1/(p:ℝ)-(1/(p:ℝ))^2) := by
    rw [sum_eq_single i]
    · exact bump_diag hp i e
    · intro j _ hj
      exact bump_off hp hj.symm e
    simp
  simp only [sq,sum_mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_congr rfl h,sum_const,nsmul_eq_mul,card_univ,label_card]
  norm_num [sq]

def sampler (e : ℕ × ℕ) : Local := fun _ x => (∑ i : Label,bump e i x)/6

theorem sampler_centered (e : ℕ × ℕ) : Centered (sampler e) := by
  constructor
  · intro p hp _ v
    let _ : Fact p.Prime := ⟨hp⟩
    rw [sampler,abs_div,abs_of_pos (by norm_num : (0:ℝ)<6),div_le_iff₀ (by norm_num)]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => bump_le e i v).trans
      (by rw [sum_const,nsmul_eq_mul,card_univ,label_card];norm_num))
  · intro p _ hp
    simp only [sampler,← sum_div]
    rw [sum_comm]
    simp only [bump_mean hp,sum_const_zero,zero_div]
  intro p _ hp
  simp only [sampler,div_pow,← sum_div]
  rw [bump_square hp,variance]
  field_simp

#print axioms sampler_centered
end
end Barycenter.Sextet


-- SixCells
namespace Barycenter.Sextet
open Finset Filter Real Barycenter.MTBox Barycenter.AbundantTwo
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {t p q r e j z m n y l : ℕ}

def stack (n p q : ℕ) (F : Fin 3 → ℕ) : Point :=
  Fin.cons n (Fin.cons p (Fin.cons q F))

def choices (t n p e j : ℕ) := tickets t (2*n+2*e) (4*p+2*e+2*j-6)
def large (t n p e j z : ℕ) :=
  (choices t n p e j).filter fun q => z < (4*p+2*e+2*j-6)-q

lemma parent_info (hp : (n,p) ∈ Triple.actual t) :
    8*t ≤ n ∧ n < 10*t ∧ Mid n p ∧ Pair n p := by
  obtain ⟨h,_,hh⟩ := mem_filter.mp hp
  obtain ⟨h,hm⟩ := mem_filter.mp h
  have hv := mem_Ico.mp (mem_product.mp h).1
  exact ⟨hv.1,hv.2,hm,hh⟩

lemma stack_mem (hp : (n,p)∈Triple.actual t) (he : e ≤ 1)
    (hq : q∈large t n p e j z)
    {F : Fin 3 → ℕ} (hf : ∀ k,F k<t) : stack n p q F ∈ block (48*t) := by
  have hq' := mem_range.mp (mem_filter.mp (mem_filter.mp hq).1).1
  obtain ⟨_,hn,_,hp',_⟩ := parent_info hp
  apply block_mem.mpr
  intro i
  refine Fin.cases (by change n<_;omega) (fun i => ?_) i
  refine Fin.cases (by change p<_;omega) (fun i => ?_) i
  refine Fin.cases (by change q<_;omega) (fun i => ?_) i
  rw [stack,Fin.cons_succ,Fin.cons_succ,Fin.cons_succ]
  have := hf i
  omega

lemma six_ne (hp : (n,p)∈Triple.actual t) (hq : q∈large t n p e j z)
    (hz : z^12 ≤ t) (hz' : 0 < z) (hl : l∈sievers z)
    (F : Fin 3 → ℕ) (i : Label) : form (e,j) i (residue l (stack n p q F)) ≠ 0 := by
  obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hl).1
  have hn (a : ℕ) (h : a.Prime) (ha' : z < a) : (a:ZMod l) ≠ 0 := by
    intro h₀
    exact (ha.trans_lt ha').ne
      ((Nat.prime_dvd_prime_iff_eq hb h).mp ((ZMod.natCast_eq_zero_iff _ _).mp h₀))
  have hzt := (Nat.le_self_pow (by decide : 12 ≠ 0) z).trans hz
  obtain ⟨h₁,h₂,⟨h₃,h₄⟩,h₅,h₆,h₇⟩ := parent_info hp
  obtain ⟨hq,hzq⟩ := mem_filter.mp hq
  obtain ⟨_,r,⟨h₈,h₉,h₁₀⟩,h₁₁,h₁₂,_,⟨h₁₃,h₁₄⟩,h₁₅,_,_,h₁₆⟩ := mem_filter.mp hq
  have hw (u : Dim → ℕ) (a : Dim) : residue l u a = (u a : ZMod l) := rfl
  have hq0 : stack n p q F 0=n := rfl
  have hq1 : stack n p q F 1=p := rfl
  have hq2 : stack n p q F 2=q := rfl
  have hx : (r:ZMod l)=4*p+2*e+2*j-6-q := by
    have hh : r=4*p+2*e+2*j-6-q := by omega
    rw [hh,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    rfl
  fin_cases i <;> norm_num [form,slope,shift,hw,hq0,hq1,hq2]
  · exact hn p h₆ (by omega)
  · have hh := hn _ h₇ (by omega)
    rw [Nat.cast_sub h₅.le] at hh
    exact hh
  · exact hn q h₉ (by omega)
  · have hh := hn _ h₁₀ (by omega)
    rw [Nat.cast_sub h₈.le] at hh
    push_cast at hh
    convert hh using 2
    ring
  · have hh := hn _ h₁₂ (by omega)
    rw [hx] at hh
    convert hh using 2
    ring
  have hh : ((2*n+2*e-r:ℕ):ZMod l) ≠ 0 := by
    intro hv
    have hm := h₁₆ l hb ((ZMod.natCast_eq_zero_iff _ _).mp hv)
    exact hm.not_ge ((Nat.pow_le_pow_left ha 12).trans hz)
  rw [Nat.cast_sub h₁₁.le,hx] at hh
  push_cast at hh
  convert hh using 2
  ring

lemma avoid_stack (hp : (n,p)∈Triple.actual t) (hq : q∈large t n p e j z)
    (hz : z^12 ≤ t) (hz' : 0 < z) (F : Fin 3 → ℕ) :
    survives (sampler (e,j)) (sievers z) (stack n p q F) := by
  intro l hl
  have he := six_ne hp hq hz hz' hl F
  simp only [sampler,bump,ite_eq_right (he _),sub_zero,sum_const,nsmul_eq_mul,card_univ,label_card]
  push_cast
  ring

#print axioms avoid_stack
end
end Barycenter.Sextet


-- SixHigh
namespace Barycenter.Sextet
open Finset Filter Real Barycenter.MTBox Barycenter.AbundantTwo
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {t p q r e j z m n y l : ℕ}

abbrev Entry := Σ _np : ℕ × ℕ, ℕ × (Fin 3 → ℕ)
def catalogue (t e j z : ℕ) : Finset Entry :=
  (Triple.actual t).sigma fun x =>
    large t x.1 x.2 e j z ×ˢ Fintype.piFinset fun _ : Fin 3 => range t
def encode (x : Entry) := stack x.1.1 x.1.2 x.2.1 x.2.2
def trials (t e j z : ℕ) := (catalogue t e j z).image encode

lemma code_inj : Function.Injective encode := by
  rintro ⟨⟨n,p⟩,q,F⟩ ⟨⟨m,s⟩,r,G⟩ h
  change stack n p q F = stack m s r G at h
  have hn : n=m := congrFun h 0
  have hp : p=s := congrFun h 1
  have hq : q=r := congrFun h 2
  have hf : F=G := by
    funext k
    simpa only [stack,Fin.cons_succ] using congrFun h k.succ.succ.succ
  subst m s r G
  rfl

def highTotal (t e j z : ℕ) :=
    ∑ x∈Triple.actual t,((large t x.1 x.2 e j z).card:ℝ)

lemma trials_count (t e j z : ℕ) :
    ((trials t e j z).card:ℝ) = highTotal t e j z * (t:ℝ)^3 := by
  rw [trials,card_image_of_injective _ code_inj,catalogue,card_sigma,Nat.cast_sum,highTotal,sum_mul]
  refine sum_congr rfl fun _ _ => ?_
  simp

lemma trials_info (hz : z^12 ≤ t) (hp : 0 < z) (he : e ≤ 1) (j : ℕ) :
    trials t e j z ⊆ block (48*t) ∧ ∀ x∈trials t e j z, survives (sampler (e,j)) (sievers z) x := by
  have h (x : Point) (hx : x∈trials t e j z) :
      x∈block (48*t) ∧ survives (sampler (e,j)) (sievers z) x := by
    obtain ⟨⟨⟨n,p⟩,q,F⟩,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨h₀,h₁⟩ := mem_sigma.mp hy
    obtain ⟨h₂,h₃⟩ := mem_product.mp h₁
    have hF : ∀ k,F k∈range t := Fintype.mem_piFinset.mp h₃
    exact ⟨stack_mem h₀ he h₂ (fun k => mem_range.mp (hF k)),avoid_stack h₀ h₂ hz hp F⟩
  exact ⟨fun x hx => (h x hx).1,fun x hx => (h x hx).2⟩

theorem high_bound : ∀ᶠ t : ℕ in atTop, ∃ z : ℕ, 6000 ≤ z ∧ z^12 ≤ t ∧
    ∀ e j : ℕ, e ≤ 1 → highTotal t e j z * (log t)^6 ≤ major*(t:ℝ)^3 := by
  filter_upwards [system_bound] with t h
  obtain ⟨z,hz,hb,hu⟩ := h
  have hp : 0 < z := by omega
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hb
  have hz' := (Nat.pow_le_pow_right hp (by decide : 12 ≤ 600)).trans hb
  refine ⟨z,hz,hz',fun e j he => ?_⟩
  obtain ⟨hs,hv⟩ := trials_info hz' hp he j
  have ha := hu (sampler_centered (e,j)) hs hv
  rw [trials_count] at ha
  apply le_of_mul_le_mul_right _ (by positivity : 0<(t:ℝ)^3)
  linarith only [ha]

#print axioms high_bound
end
end Barycenter.Sextet


-- SixTail
namespace Barycenter.Sextet
open Finset Filter Real Barycenter.MTBox Barycenter.AbundantTwo
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {t p q r e j z m n y l : ℕ}


lemma low_count (t n p e j z : ℕ) :
    (choices t n p e j).card ≤ (large t n p e j z).card + (z+1) := by
  let U := choices t n p e j
  let S := large t n p e j z
  let y := 4*p+2*e+2*j-6
  have h : (U \ S).card ≤ (range (z+1)).card := by
    apply card_le_card_of_injOn (fun q => y-q)
    · intro q hq
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hq
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (le_of_not_gt (fun hv => hb (mem_filter.mpr ⟨ha,hv⟩)))
    intro q hq r hr he
    have hi (a : ℕ) (ha : a∈U\S) : a ≤ y := by
      obtain ⟨_,b,_,_,_,_,_,he,_⟩ := mem_filter.mp (mem_sdiff.mp ha).1
      change a+b=y at he
      omega
    have := hi _ hq
    have := hi _ hr
    change y-q = y-r at he
    omega
  have hs : S ⊆ U := filter_subset _ _
  rw [card_range,card_sdiff_of_subset hs] at h
  change U.card ≤ S.card + (z+1)
  omega

lemma actual_upper (t : ℕ) : (Triple.actual t).card ≤ 20*t^2 := by
  have hs : Triple.actual t ⊆ Ico (8*t) (10*t) ×ˢ range (10*t) :=
    (filter_subset _ _).trans (filter_subset _ _)
  refine (card_le_card hs).trans ?_
  rw [card_product,card_range,Nat.card_Ico,show 10*t-8*t=2*t by omega]
  exact le_of_eq (by ring)

def total (t e j : ℕ) :=
    ∑ x∈Triple.actual t,((choices t x.1 x.2 e j).card:ℝ)

lemma tail_count (t e j z : ℕ) :
    total t e j ≤ highTotal t e j z + 20*(t:ℝ)^2*((z:ℝ)+1) := by
  have h (u : ℕ × ℕ) (_ : u∈Triple.actual t) :
      ((choices t u.1 u.2 e j).card:ℝ) ≤ (large t u.1 u.2 e j z).card+((z:ℝ)+1) := by
    exact_mod_cast low_count t u.1 u.2 e j z
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have hx := actual_upper t
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hx :
    ((Triple.actual t).card:ℝ) ≤ 20*(t:ℝ)^2) (by positivity)) _

lemma tail_budget (hl : (log t)^12 ≤ (t:ℝ)) (hz : z^12 ≤ t) (hp : 0 < z) :
    (20*(t:ℝ)^2*((z:ℝ)+1))*(log t)^6 ≤ 40*(t:ℝ)^3 := by
  have he : (z:ℝ)^2 ≤ (t:ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right hp (by decide : 2 ≤ 12)).trans hz
  have hh : ((z:ℝ)+1)*(log t)^6 ≤ 2*t := by
    have hx : (1:ℝ) ≤ z := by exact_mod_cast hp
    have hb : (z:ℝ)+1 ≤ 2*z := by linarith
    have hd : 0 ≤ (log t)^6 := by positivity
    linarith only [mul_le_mul_of_nonneg_right hb hd,he,hl,sq_nonneg ((log t)^6-z)]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (t:ℝ))]

theorem total_upper : ∀ᶠ t : ℕ in atTop, ∀ e j : ℕ, e ≤ 1 →
    total t e j*(log t)^6 ≤ (major+40)*(t:ℝ)^3 := by
  filter_upwards [high_bound,Barycenter.Combine.large_eventually] with t h ht e j he
  obtain ⟨z,hz,hu,hh⟩ := h
  have ht' := tail_budget ht.h₄ hu (by omega)
  have ha := mul_le_mul_of_nonneg_right (tail_count t e j z)
    (by positivity : 0 ≤ (log t)^6)
  linarith only [ha,ht',hh e j he]

#print axioms total_upper
#print axioms tail_count
#print axioms tail_budget
end
end Barycenter.Sextet


-- SixRange
namespace Barycenter.Sextet
open Finset Filter Real Barycenter.MTBox Barycenter.AbundantTwo
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {t p q r e j z m n y l : ℕ}

variable {C ε : ℝ}

def largeFibres (t : ℕ) (C : ℝ) (e j : ℕ) := (Triple.actual t).filter fun x =>
  C*t < ((choices t x.1 x.2 e j).card:ℝ)*(log t)^4
def exceptional (t : ℕ) (C : ℝ) :=
  Triple.cases14.biUnion fun a => largeFibres t C a.1 a.2

lemma by_total (ht : 2 ≤ t) (C : ℝ)
    (hu : total t e j*(log t)^6 ≤ (major+40)*(t:ℝ)^3)
    (hl : (t:ℝ)^2 ≤ 256*(Triple.actual t).card*(log t)^2) :
    ((largeFibres t C e j).card:ℝ)*C ≤ 256*(major+40)*(Triple.actual t).card := by
  let U := largeFibres t C e j
  have h (x : ℕ × ℕ) (hx : x∈U) :
      C*t ≤ ((choices t x.1 x.2 e j).card:ℝ)*(log t)^4 := (mem_filter.mp hx).2.le
  have he := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,← sum_mul] at he
  have hh := he.trans (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
    (f:=fun x : ℕ × ℕ => ((choices t x.1 x.2 e j).card:ℝ)) (show U ⊆ Triple.actual t from filter_subset _ _)
    (fun _ _ _ => Nat.cast_nonneg _)) (by positivity : 0 ≤ (log t)^4))
  have h₁ := mul_le_mul_of_nonneg_right hh (sq_nonneg (log t))
  have h₂ := mul_le_mul_of_nonneg_right hl (by have := major_pos;positivity : 0 ≤ (major+40)*t)
  have hp : 0 < log t := log_pos (by exact_mod_cast ht)
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)*(log t)^2 by positivity)
  change _ ≤ total t e j*(log t)^4*(log t)^2 at h₁
  unfold U at h₁
  linarith only [h₁,h₂,hu]

lemma exception_count (h : 0 ≤ C)
    (hu : ∀ e j : ℕ, e ≤ 1 →
      ((largeFibres t C e j).card:ℝ)*C ≤ 256*(major+40)*(Triple.actual t).card) :
    ((exceptional t C).card:ℝ)*C ≤ 3584*(major+40)*(Triple.actual t).card := by
  have hc : ((exceptional t C).card:ℝ) ≤
      ∑ a∈Triple.cases14,((largeFibres t C a.1 a.2).card:ℝ) := by
    exact_mod_cast card_biUnion_le (s:=Triple.cases14) (t:=fun a => largeFibres t C a.1 a.2)
  refine (mul_le_mul_of_nonneg_right hc h).trans ?_
  rw [sum_mul]
  have hv (a : ℕ × ℕ) (ha : a∈Triple.cases14) :
      ((largeFibres t C a.1 a.2).card:ℝ)*C ≤ 256*(major+40)*(Triple.actual t).card :=
    hu _ _ (by have := mem_range.mp (mem_product.mp ha).1;omega)
  refine (sum_le_sum hv).trans ?_
  rw [sum_const,nsmul_eq_mul,show Triple.cases14.card=14 by unfold Triple.cases14;simp]
  push_cast
  exact le_of_eq (by ring)

def markov (ε : ℝ) := 7168*(major+40)/ε

theorem typical (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∃ E : Finset (ℕ × ℕ), (E.card:ℝ) ≤ ε*(Triple.actual t).card ∧
      ∀ x∈Triple.actual t,x∉E → ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
      ((choices t x.1 x.2 e j).card:ℝ)*(log t)^4 ≤ markov ε*t ∧
      (((2*x.1+2*e)%3=0 ∨ (2*x.1+2*e)%3=(4*x.2+2*e+2*j-6)%3) →
        (t:ℝ) < 2000000000000*((choices t x.1 x.2 e j).card:ℝ)*(log t)^4) := by
  have h := major_pos
  have hc : 0 < markov ε := by unfold markov;positivity
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [total_upper,Triple.actual_lower,many_two 1,eventually_ge_atTop (2:ℕ),
    hg.eventually_ge_atTop (2/ε)] with t hu hl hm ht hv
  change 2/ε ≤ log t at hv
  have he := exception_count hc.le (fun e j h' => by_total ht _ (hu e j h') hl)
  have h₁ : ((exceptional t (markov ε)).card:ℝ) ≤ ε/2*(Triple.actual t).card := by
    apply le_of_mul_le_mul_right _ hc
    refine he.trans_eq ?_
    unfold markov
    field_simp
    ring
  have h₂ : ((excluded t).card:ℝ) ≤ ε/2*(Triple.actual t).card := by
    have hh := hm.1
    rw [pow_one] at hh
    have ha := (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (excluded t).card)).trans hh
    rw [← mul_div_assoc,div_le_iff₀ hε] at ha
    linarith
  let E := excluded t ∪ exceptional t (markov ε)
  have h₃ : (E.card:ℝ) ≤ ((excluded t).card:ℝ) + ((exceptional t (markov ε)).card:ℝ) := by
    exact_mod_cast card_union_le _ _
  refine ⟨E,by linarith only [h₁,h₂,h₃],fun x hx hE e j he hj => ?_⟩
  have h₄ : x∉excluded t := fun h => hE (mem_union_left _ h)
  have h₅ : x∉largeFibres t (markov ε) e j := fun h =>
    hE (mem_union_right _ (mem_biUnion.mpr ⟨(e,j),mem_product.mpr
      ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩,h⟩))
  obtain ⟨hn,hn',hm',_⟩ := parent_info hx
  exact ⟨le_of_not_gt (fun h => h₅ (mem_filter.mpr ⟨hx,h⟩)),hm.2.2 _ _ hn hn' hm' h₄ e j he hj⟩

#print axioms typical
end
end Barycenter.Sextet


-- SixSupply
namespace Barycenter.Sextet
open Finset Filter Real Barycenter.MTBox Barycenter.AbundantTwo
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {t p q r e j z m n y l : ℕ}

open P2Rows

def index (t e i : ℕ) := 6*(8*t/6+1+i)+2*e
def rows (t e : ℕ) := (range (t/4)).image (index t e) \ blockedRows excluded 3 t

lemma rows_info (ht : 16 ≤ t) (he : e ≤ 1) (hn : n ∈ rows t e) :
    8*t ≤ n ∧ n < 10*t ∧ Even n ∧ n∉blockedRows excluded 3 t ∧ (2*n+2*e)%3=0 := by
  obtain ⟨hn,hb⟩ := mem_sdiff.mp hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  have hi' := mem_range.mp hi
  unfold index at *
  rw [Nat.even_iff]
  exact ⟨by omega,by omega,by omega,hb,by omega⟩

lemma rows_count (ht : 16 ≤ t) (e : ℕ) (hl : 16 ≤ log t)
    (hb : ((blockedRows excluded 3 t).card:ℝ)*log t ≤ t) :
    (t:ℝ) ≤ 8*(rows t e).card := by
  have hs : 16*(blockedRows excluded 3 t).card ≤ t := by
    exact_mod_cast (show 16*((blockedRows excluded 3 t).card:ℝ) ≤ t by
      linarith only [hb,mul_le_mul_of_nonneg_left hl
        (Nat.cast_nonneg (α:=ℝ) (blockedRows excluded 3 t).card)])
  have hi : Function.Injective (index t e) := by
    intro a b h
    unfold index at h
    omega
  let S := (range (t/4)).image (index t e)
  let E := blockedRows excluded 3 t
  have ha : S ⊆ rows t e ∪ E := by
    intro n hn
    by_cases h : n∈E
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hn,h⟩)
  have hh := (card_le_card ha).trans (card_union_le _ _)
  unfold S E at hh
  rw [card_image_of_injective _ hi,card_range] at hh
  exact_mod_cast (show t ≤ 8*(rows t e).card by omega)

def group (t n : ℕ) := (rowGood 3 t n).image (fun p => (n,p))
def picked (t e : ℕ) := (rows t e).biUnion (group t)

lemma picked_count (t e : ℕ) :
    ((picked t e).card:ℝ) = ∑ n∈rows t e, ((rowGood 3 t n).card:ℝ) := by
  have hd : (↑(rows t e):Set ℕ).PairwiseDisjoint (group t) := by
    intro i _ j _ hn
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,he⟩ := mem_image.mp hj
    exact hn (congrArg Prod.fst he.symm)
  rw [picked,card_biUnion hd,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : Function.Injective (fun p : ℕ => (i,p)) := fun _ _ h => congrArg Prod.snd h
  rw [group,card_image_of_injective _ hi]

theorem picked_many : ∀ᶠ t : ℕ in atTop, ∀ e : ℕ, e ≤ 1 →
    (t:ℝ)^2 ≤ 256*(picked t e).card*(log t)^2 ∧
    picked t e ⊆ Triple.actual t ∧
    ∀ x ∈ picked t e,∀ j : ℕ,j ≤ 6 →
      (t:ℝ) < 2000000000000*((choices t x.1 x.2 e j).card:ℝ)*(log t)^4 := by
  filter_upwards [dense_core 0 1,eventually_ge_atTop (16:ℕ),log_event 16] with t h ht hl e he
  obtain ⟨hb,_,hd,_⟩ := h
  rw [pow_one] at hb
  have hi := rows_count ht e hl hb
  have hr (n : ℕ) (hn : n∈rows t e) :
      (t:ℝ) ≤ 32*(rowGood 3 t n).card*(log t)^2 := by
    obtain ⟨ha,hu,hh,hx,_⟩ := rows_info ht he hn
    exact (hd n ha hu hh hx).1.2.2
  have hh := sum_le_sum hr
  rw [sum_const,nsmul_eq_mul,← sum_mul,← mul_sum,← picked_count] at hh
  have hm (x : ℕ × ℕ) (hx : x∈picked t e) : x∈Triple.actual t ∧
      ∀ j : ℕ,j ≤ 6 → (t:ℝ) < 2000000000000*((choices t x.1 x.2 e j).card:ℝ)*(log t)^4 := by
    obtain ⟨n,hn,hx⟩ := mem_biUnion.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hu,he',hx,hmod⟩ := rows_info ht he hn
    obtain ⟨⟨_,_,_,_,h₁,h₂,_,hf,_⟩,_⟩ := (hd n ha hu he' hx).2 p hp
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨ha,hu⟩,
      mem_range.mpr (h₁.1.trans hu)⟩,h₂⟩,he',h₁⟩,fun j hj => hf.1 e j he hj (Or.inl hmod)⟩
  refine ⟨?_,fun x hx => (hm x hx).1,fun x hx => (hm x hx).2⟩
  linarith only [hh,mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) t)]

#print axioms picked_many
end
end Barycenter.Sextet


-- SixCombined
namespace Barycenter.Sextet
open Finset Filter Real Barycenter.MTBox Barycenter.AbundantTwo
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {t p q r e j z m n y l : ℕ}


theorem order_of_magnitude :
    ∀ᶠ t : ℕ in atTop, ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
    (t:ℝ)^3 ≤ 512000000000000*(total t e j*(log t)^6) ∧
      total t e j*(log t)^6 ≤ (major+40)*(t:ℝ)^3 := by
  filter_upwards [picked_many,total_upper] with t hp hu e j he hj
  obtain ⟨hh,hs,hx⟩ := hp e he
  refine ⟨?_,hu e j he⟩
  have hv := sum_le_sum (s:=picked t e) (fun x h => (hx x h j hj).le)
  rw [sum_const,nsmul_eq_mul,← sum_mul,← mul_sum] at hv
  have hm : (∑ x∈picked t e, ((choices t x.1 x.2 e j).card:ℝ)) ≤ total t e j :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _)
  have ha := hv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2000000000000)) (show 0 ≤ (log t)^4 by positivity))
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (log t)),
    mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) t)]

#print axioms order_of_magnitude
end
end Barycenter.Sextet

