import RowSampler
import RowLog
import TwoPrimes
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {q r y l : ℕ}
def labels (m : ℕ) := (range m).filter fun q => Pair m q ∧ Mid m q
def work (m y : ℕ) := (labels m).filter fun q => q≤y ∧ y-q∈labels m

lemma in_labels : q∈labels m ↔ Pair m q ∧ Mid m q := by
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_range.mpr h.1.1,h⟩⟩
lemma in_work : q∈work m y ↔ q∈labels m ∧ q≤y ∧ y-q∈labels m := mem_filter

lemma avoid_label (hq : q∈labels m) (hm : 4*z < m) (hl : l∈sievers z) :
    ¬ ((q:ZMod l)=0 ∨ (q:ZMod l)=m) := by
  obtain ⟨ha,hb⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hl).1
  have hn (a : ℕ) (h : a.Prime) (ha' : z < a) : (a:ZMod l) ≠ 0 := by
    intro h₀
    exact (ha.trans_lt ha').ne
      ((Nat.prime_dvd_prime_iff_eq hb h).mp ((ZMod.natCast_eq_zero_iff _ _).mp h₀))
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄,h₅⟩ := in_labels.mp hq
  rintro (h|h)
  · exact hn q h₂ (by omega) h
  apply hn (m-q) h₃ (by omega)
  rw [Nat.cast_sub h₁.le,h,sub_self]

def stack (y q r : ℕ) : Point := ![y,q,r]
def which (q r : ℕ) (b : Bool) := if b then r else q

lemma stack_mem (hq : q∈work m y) (hr : r∈work m y) (hm : 2*m < 48*t) :
    stack y q r ∈ block (48*t) := by
  obtain ⟨ha,hb,hc⟩ := in_work.mp hq
  have := (in_labels.mp ha).1.1
  have := (in_labels.mp hc).1.1
  have := (in_labels.mp (in_work.mp hr).1).1.1
  apply block_mem.mpr
  intro i
  fin_cases i
  · change y < _
    omega
  · change q < _
    omega
  change r < _
  omega

lemma avoid_stack (hq : q∈work m y) (hr : r∈work m y) (hm : 4*z < m) :
    survives (sampler m) (sievers z) (stack y q r) := by
  intro l hl
  have he (i : Label) : ¬ (slope i (residue l (stack y q r)) = 0 ∨
      slope i (residue l (stack y q r)) = m) := by
    rcases i with ⟨b,u⟩
    have h : which q r b ∈ work m y := by cases b;exact hq;exact hr
    obtain ⟨h₁,h₂,h₃⟩ := in_work.mp h
    have ho : stack y q r (owner b) = which q r b := by cases b <;> rfl
    cases u
    · simpa only [slope,residue,Bool.false_eq_true,ite_false,ho] using avoid_label h₁ hm hl
    have hh := avoid_label h₃ hm hl
    rw [Nat.cast_sub h₂] at hh
    simp only [slope,residue,ite_true,ho]
    exact hh
  simp only [sampler,center,ite_eq_right (he _),sub_zero,sum_const,nsmul_eq_mul,card_univ,label_card]
  push_cast
  rw [cost]
  have hw : 0 < width m l := by unfold width;split <;> norm_num
  have hl' : 0 < l := (sievers_valid z l hl).1.pos
  field_simp

#print axioms avoid_stack
end
end Barycenter.RowEight
