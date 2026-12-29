-- A collision in the same parent, branch, target and all four residues.
-- find_collision.py discovers the example. Every assertion below uses Lean only.
import ParityResidue
namespace Barycenter.Parity
open Finset Real Filter Triple AbundantTwo Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {t m n y q r s p u e j : ℕ} {w : ℕ → ℝ}

set_option maxRecDepth 6000

private lemma p131171 : Nat.Prime 131171 := by norm_num
private lemma p130973 : Nat.Prime 130973 := by norm_num
private lemma p139597 : Nat.Prime 139597 := by norm_num
private lemma p384691 : Nat.Prime 384691 := by norm_num
private lemma p385087 : Nat.Prime 385087 := by norm_num
private lemma p139201 : Nat.Prime 139201 := by norm_num
private lemma p169627 : Nat.Prime 169627 := by norm_num
private lemma p354661 : Nat.Prime 354661 := by norm_num
private lemma p355057 : Nat.Prime 355057 := by norm_num
private lemma p229 : Nat.Prime 229 := by norm_num
private lemma p739 : Nat.Prime 739 := by norm_num

def localView (D m y q : ℕ) := (q%D,(m-q)%D,(y-q)%D,(fourth m y q)%D)

lemma parent_example : Even 262144 ∧ Pair 262144 131171 ∧ Mid 262144 131171 ∧
    8*32768 ≤ 262144 ∧ 262144 < 10*32768 ∧
    524288 = 2*262144+2*0 ∧ 524684 = 4*131171+2*0+2*3-6 ∧ 524288%3 = 524684%3 := by
  exact ⟨Nat.even_iff.mpr rfl,⟨by decide,p131171,p130973⟩,by unfold Mid; decide,by decide,by decide,rfl,rfl,rfl⟩

lemma prime_example : 139597 ∈ tickets 32768 524288 524684 ∧
    (fourth 524288 524684 139597).Prime ∧ liouvilleSign (fourth 524288 524684 139597) = -1 := by
  have h := strict_prime p139201 (t:=32768) (by decide)
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (by decide),385087,⟨by decide,p139597,p384691⟩,
    by decide,p385087,by decide,by unfold Mid; decide,rfl,h⟩,p139201,?_⟩
  change liouvilleSign 139201 = -1
  rw [sign_formula h,ite_eq_left p139201]

lemma composite_example : 169627 ∈ tickets 32768 524288 524684 ∧
    fourth 524288 524684 169627 = 229*739 ∧ Nat.Prime 229 ∧ Nat.Prime 739 ∧
    liouvilleSign (fourth 524288 524684 169627) = 1 := by
  obtain ⟨h,h'⟩ := semiprime (t:=32768) p229 p739 (by decide) (by decide)
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (by decide),355057,⟨by decide,p169627,p354661⟩,
    by decide,p355057,by decide,by unfold Mid; decide,rfl,h⟩,rfl,p229,p739,h'⟩

theorem same_position :
    139597 ∈ tickets 32768 524288 524684 ∧ 169627 ∈ tickets 32768 524288 524684 ∧
    localView 30030 524288 524684 139597 = localView 30030 524288 524684 169627 ∧
    liouvilleSign (fourth 524288 524684 139597) = -1 ∧
    liouvilleSign (fourth 524288 524684 169627) = 1 :=
  ⟨prime_example.1,composite_example.1,rfl,prime_example.2.2,composite_example.2.2.2.2⟩

theorem no_local_rule :
    ¬∃ f : ℕ × ℕ × ℕ × ℕ → ℝ, ∀ q∈tickets 32768 524288 524684,
       liouvilleSign (fourth 524288 524684 q) = f (localView 30030 524288 524684 q) := by
  rintro ⟨f,h⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := same_position
  have ha := h _ h₁
  have hb := h _ h₂
  rw [h₄,h₃] at ha
  rw [h₅] at hb
  linarith only [ha,hb]

#print axioms parent_example
#print axioms prime_example
#print axioms composite_example
#print axioms same_position
#print axioms no_local_rule
end
end Barycenter.Parity
