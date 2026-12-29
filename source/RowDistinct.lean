import RowPairs
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {y q r : ℕ}

def Quad (m y q r : ℕ) : Prop :=
  Pair m q ∧ Mid m q ∧ Pair m r ∧ Mid m r ∧ q+r=y ∧
    q ≠ m-q ∧ q ≠ r ∧ q ≠ m-r ∧ m-q ≠ r ∧ m-q ≠ m-r ∧ r ≠ m-r

def full (m y : ℕ) := (range m).filter fun q => ∃ r, Quad m y q r

lemma full_mem : q∈full m y ↔ ∃ r, Quad m y q r := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨r,hr⟩
  exact mem_filter.mpr ⟨mem_range.mpr hr.1.1,r,hr⟩

lemma work_to_full (hy : y ≠ m) : (work m y).card ≤ (full m y).card + 3 := by
  let bad : Finset ℕ := {y/2,m/2,y-m/2}
  have hs : work m y ⊆ full m y ∪ bad := by
    intro q hq
    by_cases h : q∈bad
    · exact mem_union_right _ h
    refine mem_union_left _ (full_mem.mpr ⟨y-q,?_⟩)
    obtain ⟨ha,hb,hc⟩ := in_work.mp hq
    obtain ⟨h₁,h₂⟩ := in_labels.mp ha
    obtain ⟨h₃,h₄⟩ := in_labels.mp hc
    have := h₁.1
    have := h₃.1
    simp only [bad,mem_insert,mem_singleton] at h
    exact ⟨h₁,h₂,h₃,h₄,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  have hh : bad.card ≤ 3 := by
    unfold bad
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ (by simp))))
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hh _))

lemma four_bound (hy : y ≠ m) (hc : 8 ≤ (work m y).card) :
    count m y ≤ 2 * ((full m y).card:ℝ) := by
  have := work_to_full hy
  unfold count
  exact_mod_cast (show (work m y).card ≤ 2 * (full m y).card by omega)

lemma target_range (hq : q∈full m y) :
    m ≤ 2*y ∧ 2*y ≤ 3*m := by
  obtain ⟨r,_,ha,_,hb,he,_⟩ := full_mem.mp hq
  unfold Mid at ha hb
  omega

#print axioms work_to_full
#print axioms four_bound
end
end Barycenter.RowEight
