import RowBox
namespace Barycenter.RowEight.Ten
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

abbrev SetP := Finset ℕ
abbrev Local := ∀ p : ℕ, Vec p → ℝ

def valid (P : SetP) := ∀ p∈P, p.Prime ∧ 18 ≤ p
def level (P : SetP) := ∏ p∈P,p
/-- The even row n recovered from a child modulus m=2n+2e, e=0 or 1. -/
def parent (m : ℕ) := max 1 (2*(m/4))
def width (m p : ℕ) : ℝ := if p∣m then 1 else 2
def cost (m p : ℕ) := 4*width m p + width (parent m) p
def coefficient (m : ℕ) (P : SetP) : ℝ := ∏ p∈P,cost m p
def charge (m : ℕ) (P : SetP) : ℝ := ∏ p∈P,cost m p/(p:ℝ)
def variance (m p : ℕ) : ℝ := (cost m p*(p:ℝ) - (4*(width m p)^2+(width (parent m) p)^2))/((cost m p)^2*(p:ℝ)^2)
lemma cost_bounds (m p : ℕ) : 0 < cost m p ∧ cost m p ≤ 10 := by
  unfold cost width
  split_ifs <;> norm_num
def wave (f : Local) (P : SetP) (x : Point) := ∏ p∈P, f p (residue p x)

structure Centered (m : ℕ) (f : Local) : Prop where
  bounded : ∀ p : ℕ, p.Prime → 18 ≤ p → ∀ v : Vec p, |f p v| ≤ 1
  mean : ∀ (p : ℕ) [Fact p.Prime],18 ≤ p → ∑ v,f p v = 0
  second : ∀ (p : ℕ) [Fact p.Prime],18 ≤ p → ∑ v,(f p v)^2 = (p:ℝ)^3 * variance m p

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

lemma coefficient_le (m : ℕ) (hs : valid S) : coefficient m S ≤ (level S:ℝ) := by
  rw [coefficient,level,Nat.cast_prod]
  refine prod_le_prod₀ (fun p _ => (cost_bounds m p).1.le) fun p hp => ?_
  exact (cost_bounds m p).2.trans (by exact_mod_cast ((by decide : 10 ≤ 18).trans (hs p hp).2))

lemma level_card (hs : valid S) : S.card ≤ level S := by
  have hu : S ⊆ Icc 1 (level S) := by
    intro i hi
    exact mem_Icc.mpr ⟨(hs i hi).1.pos,Nat.le_of_dvd (level_pos hs) (level_dvd hi)⟩
  simpa using card_le_card hu

lemma wave_abs (hf : Centered m f) (hs : valid S) (x : Point) : |wave f S x| ≤ 1 := by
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

lemma cancel {p : ℕ} (hf : Centered m f) (hs : valid S) (ht : valid T)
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
  have he : ∑ v,f p v = (p:ℝ)^3 * 0 := by rw [hf.mean p ha,mul_zero]
  have hu := average_out hd hA hB (hf.bounded p hp ha) he hl hr
  rw [zero_mul,zero_add] at hu
  refine le_trans ?_ hu
  refine le_of_eq (sum_congr rfl fun x _ => ?_)
  unfold A wave
  rw [prod_insert hb]
  ring

#print axioms cancel

lemma variance_bounds (m : ℕ) (hp : 18 ≤ p) :
    0 ≤ variance m p ∧ variance m p ≤ 1 ∧ (cost m p)^2 * variance m p ≤ cost m p/(p:ℝ) := by
  have hh : (18:ℝ) ≤ p := by exact_mod_cast hp
  have ht : 0 < (p:ℝ) := by linarith
  unfold variance cost width
  split_ifs
  all_goals
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    constructor
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
    field_simp
    linarith

lemma squares (hf : Centered m f) (hs : valid S) (hl : level S ≤ R) (hr : R ≤ N) :
    ∑ x∈block N,(wave f S x)^2 ≤
      (N:ℝ)^3 * (∏ p∈S,variance m p) + (S.card:ℝ) * rim N R := by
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
    have hv := variance_bounds m ha
    refine he.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h₃ hv.1) _).trans ?_)
    have ht := mul_le_of_le_one_left
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) S.card) (rim_pos N R)) hv.2.1
    linarith only [ht]

lemma distinct_one (hf : Centered m f) (hs : valid S) (ht : valid T)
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

lemma distinct (hf : Centered m f) (hs : valid S) (ht : valid T)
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
end Barycenter.RowEight.Ten
