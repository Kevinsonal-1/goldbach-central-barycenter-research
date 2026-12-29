import RowPairs
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

variable {q r y b : ℕ}

def part (m d b : ℕ) := (labels m).filter fun q => q%d=b
def strip (m d : ℕ) := (scope m).filter fun y => y%d=m%d

lemma heavy_part (m : ℕ) (hd : 0 < d) :
    ∃ b : ℕ, (labels m).card ≤ d * (part m d b).card := by
  obtain ⟨a,_,ha⟩ := exists_max_image (range d) (fun b => (part m d b).card)
    ⟨0,mem_range.mpr hd⟩
  have hsum : ∑ b∈range d,(part m d b).card = (labels m).card := by
    unfold part
    rw [sum_card_fiberwise_eq_card_filter _ _ (fun q => q%d),filter_true_of_mem]
    exact fun q _ => mem_range.mpr (Nat.mod_lt q hd)
  refine ⟨a,?_⟩
  rw [← hsum]
  exact (sum_le_sum ha).trans_eq (by simp)

lemma complement (hq : q∈labels m) : m-q∈labels m := by
  obtain ⟨ha,hb⟩ := in_labels.mp hq
  exact in_labels.mpr ⟨pair_flip ha,mid_flip hb⟩

lemma strip_sum (m d b : ℕ) :
    (part m d b).card^2 ≤ ∑ y∈strip m d,(work m y).card := by
  rw [sq,←card_product,←card_sigma]
  refine card_le_card_of_injOn (fun x : ℕ × ℕ => (⟨x.1+(m-x.2),x.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
  · rintro ⟨q,r⟩ hx
    obtain ⟨hq,hr⟩ := mem_product.mp hx
    obtain ⟨hq,ha⟩ := mem_filter.mp hq
    obtain ⟨hr,hb⟩ := mem_filter.mp hr
    have hq' := (in_labels.mp hq).1.1
    have hr' := (in_labels.mp hr).1.1
    apply mem_sigma.mpr
    constructor
    · refine mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),?_⟩
      change (q+(m-r))%d=m%d
      rw [Nat.add_mod,ha,←hb,←Nat.add_mod,Nat.add_sub_of_le hr'.le]
    apply in_work.mpr
    exact ⟨hq,Nat.le_add_right _ _,by simpa using complement hr⟩
  rintro ⟨q,r⟩ hx ⟨q',r'⟩ hy h
  have hx' := (in_labels.mp (mem_filter.mp (mem_product.mp hx).2).1).1.1
  have hy' := (in_labels.mp (mem_filter.mp (mem_product.mp hy).2).1).1.1
  have ha : q+(m-r)=q'+(m-r') := congrArg Sigma.fst h
  have hb : q=q' := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) h
  exact Prod.ext hb (by dsimp at hx' hy'; omega)

lemma mass_lower (m : ℕ) (hd : 0 < d) :
    ((labels m).card:ℝ)^2 ≤ (d:ℝ)^2 * ∑ y∈strip m d,count m y := by
  obtain ⟨b,hb⟩ := heavy_part m hd
  have hh := Nat.pow_le_pow_left hb 2
  rw [mul_pow] at hh
  have he := hh.trans (Nat.mul_le_mul_left _ (strip_sum m d b))
  unfold count
  exact_mod_cast he

#print axioms mass_lower
end
end Barycenter.RowEight
