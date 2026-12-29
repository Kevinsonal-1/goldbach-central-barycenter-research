import MaskSlice
namespace Barycenter.ShiftMatrix
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}

open RowsPrime

def strip (t n : ℕ) : Prop := 35*t ≤ 4*n ∧ n ≤ 9*t ∧ Even n
def columnsAt (t r : ℕ) := (columns t).filter fun p => p.Prime ∧ p%3=r
def block (Q : ℕ → Prop) (t n r : ℕ) :=
  (columnsAt t r).filter fun p => support Q n p

/-- The offset in {-2,0,2} is the unique one giving y=m (mod 3). -/
def lane (u r : ℕ) := 2+(u+7-2*r)%3

lemma lane_bounds (u r : ℕ) : 2 ≤ lane u r ∧ lane u r ≤ 4 := by
  unfold lane
  omega

lemma lane_clean (ht : 16 ≤ t) (hp : p∈columns t) (n e : ℕ) :
    Clean (2*n+2*e) (goal e (lane (n%3) (p%3)) p) := by
  have := (mem_Icc.mp hp).1
  unfold Clean goal lane
  exact ⟨by omega,by omega,Or.inr (by omega)⟩

lemma block_info (ht : 32 ≤ t) (hn : strip t n) (hp : p∈block Q t n r)
    (he : e ≤ 1) :
    let m := 2*n+2*e
    let y := goal e (lane (n%3) r) p
    Triple.box t (11*t) m y ∧ Clean m y ∧ m < y ∧ Mid n p ∧
    p.Prime ∧ Q (n-p) ∧ n < 2*p ∧ p < n ∧
    Nat.dist y (4*p+2*e) ≤ 2 ∧ ∀ q∈Triple.segment t (11*t), Mid m (y-q) := by
  obtain ⟨hc,hl,hq⟩ := mem_filter.mp hp
  obtain ⟨hp',hpr,hr⟩ := mem_filter.mp hc
  have hcl := lane_clean (by omega : 16 ≤ t) hp' n e
  rw [hr] at hcl
  have := mem_Icc.mp hp'
  have := lane_bounds (n%3) r
  obtain ⟨ha,hb,x,hx⟩ := hn
  refine ⟨?_,hcl,?_,?_,hpr,hq,hl,?_,?_,?_⟩
  · unfold Triple.box goal
    omega
  · unfold goal
    omega
  · unfold Mid
    omega
  · omega
  · unfold Nat.dist goal
    omega
  · intro q hh
    have := mem_Ioc.mp hh
    unfold Mid goal
    omega

lemma block_board (ht : 32 ≤ t) (he : e ≤ 1)
    (hM : ∀ n∈M, strip t n ∧ n%3=u) (Q : ℕ → Prop) (r : ℕ) :
    Board t (11*t) (cells Q M (columnsAt t r) e (lane u r)) := by
  intro x hx
  obtain ⟨⟨n,p⟩,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨h,hq⟩ := mem_filter.mp hp
  obtain ⟨hn,hc⟩ := mem_product.mp h
  have hs := (hM n hn)
  have hh := block_info ht hs.1
    (show p∈block Q t n r from mem_filter.mpr ⟨hc,hq⟩) he
  rw [hs.2] at hh
  exact ⟨hh.1,hh.2.1⟩

#print axioms lane_clean
#print axioms block_info
#print axioms block_board
end
end Barycenter.ShiftMatrix
