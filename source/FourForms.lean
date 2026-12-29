-- Uses the consolidated JointOverlap module.
import JointOverlap
namespace Barycenter.Quartet
open Finset Filter Real Barycenter.Overlap
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


abbrev Label := Bool × Bool
def owner (b : Bool) : Dim := if b then 2 else 1
def slope {K : Type} [CommRing K] (i : Label) (x : Dim → K) : K :=
  if i.2 then x 0 - x (owner i.1) else x (owner i.1)
def form (_e : ℕ) (i : Label) (v : Vec p) : ZMod p := slope i v
def axisV (i : Dim) : Dim → ℤ := fun k => if k=i then 1 else 0
def span2 (i j : Label) : Dim × Dim :=
  if i.1=j.1 then (0,owner i.1) else (owner i.1,owner j.1)

def witness (i j : Label) : Dim → ℤ :=
  let c := span2 i j
  fun k => slope j (axisV c.2) * axisV c.1 k - slope j (axisV c.1) * axisV c.2 k

lemma label_card : Fintype.card Label = 4 := by simp [Label]

lemma slope_add {K : Type} [CommRing K] (i : Label) (x y : Dim → K) (c : K) :
    slope i (x+c • y) = slope i x + c * slope i y := by
  rcases i with ⟨b,s⟩
  cases s <;> simp [slope]
  ring

lemma slope_of_int (p : ℕ) (i : Label) (v : Dim → ℤ) :
    slope i (fun k => (v k:ZMod p)) = ((slope i v:ℤ):ZMod p) := by
  rcases i with ⟨b,s⟩
  cases s <;> simp [slope]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4800000 in
lemma checked_minors : ∀ i j : Label, i ≠ j →
    slope j (witness i j) = 0 ∧ (slope i (witness i j)).natAbs ∈ Finset.Icc 1 4 := by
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
  let a : Label := (false,false)
  let b : Label := (true,true)
  by_cases h : i=a
  · obtain ⟨v,hv,_⟩ := independent hp (show i≠b by rw [h];decide)
    exact ⟨v,hv⟩
  obtain ⟨v,hv,_⟩ := independent hp h
  exact ⟨v,hv⟩

#print axioms checked_minors
#print axioms independent
end
end Barycenter.Quartet

namespace Barycenter.Quartet
open Finset Filter Real Barycenter.Overlap
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable [Fact p.Prime] {i j : Label}

def bump (e : ℕ) (i : Label) {p : ℕ} (x : Vec p) : ℝ :=
  1/(p:ℝ) - if form e i x = 0 then 1 else 0

lemma bump_le (e : ℕ) (i : Label) (x : Vec p) : |bump e i x| ≤ 1 := by
  have h : p.Prime := Fact.out
  have hp : (1:ℝ) ≤ p := by exact_mod_cast h.pos
  have hu := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hp
  have ht : 0 ≤ 1/(p:ℝ) := by positivity
  unfold bump
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma form_step (e : ℕ) (i : Label) (x v : Vec p) (u : ZMod p) :
    form e i (x+u • v) = form e i x + u*slope i v := by
  rw [form,form,slope_add]

lemma bump_sum (e : ℕ) (x v : Vec p) (h : slope i v ≠ 0) :
    ∑ u : ZMod p, bump e i (x+u • v) = 0 := by
  have he (u : ZMod p) :
      form e i (x+u • v) = 0 ↔ u = (-form e i x)/slope i v := by
    rw [form_step,eq_div_iff h,add_eq_zero_iff_neg_eq,eq_comm]
  simp only [bump,he,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul]
  have hp := (Fact.out : p.Prime).pos
  field_simp
  ring

lemma bump_zero (e : ℕ) {v : Vec p} (h : slope i v ≠ 0)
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

lemma bump_mean (hp : 18 ≤ p) (i : Label) (e : ℕ) :
    ∑ x : Vec p, bump e i x = 0 := by
  obtain ⟨v,hv⟩ := active hp i
  simpa only [mul_one] using bump_zero e hv (fun _ => 1) (fun _ _ => rfl)

lemma bump_off (hp : 18 ≤ p) (h : i ≠ j) (e : ℕ) :
    ∑ x : Vec p,bump e i x * bump e j x = 0 := by
  obtain ⟨v,hv,hw⟩ := independent hp h
  exact bump_zero e hv (bump e j) (fun x u => by simp [bump,form_step,hw])

#print axioms bump_off
end
end Barycenter.Quartet
