import RowFibers
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

lemma part_sum (m d b : ℕ) :
    (part m d b).card^2 ≤ ∑ y∈strip m d,((work m y).filter fun q => q%d=b).card := by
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
    refine mem_filter.mpr ⟨?_,ha⟩
    apply in_work.mpr
    exact ⟨hq,Nat.le_add_right _ _,by simpa using complement hr⟩
  rintro ⟨q,r⟩ hx ⟨q',r'⟩ hy h
  have hx' := (in_labels.mp (mem_filter.mp (mem_product.mp hx).2).1).1.1
  have hy' := (in_labels.mp (mem_filter.mp (mem_product.mp hy).2).1).1.1
  have ha : q+(m-r)=q'+(m-r') := congrArg Sigma.fst h
  have hb : q=q' := congrArg (fun x : Σ _ : ℕ, ℕ => x.2) h
  exact Prod.ext hb (by dsimp at hx' hy'; omega)


lemma parts (A : Finset ℕ) (hd : 0 < d) :
    ∑ b∈range d,((A.filter fun q => q%d=b).card:ℝ) = A.card := by
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter _ _ (fun q => q%d),filter_true_of_mem]
  exact fun q _ => mem_range.mpr (Nat.mod_lt q hd)

lemma mass_joint (m : ℕ) (hd : 0 < d) :
    ((labels m).card:ℝ)^2 ≤ (d:ℝ) * ∑ y∈strip m d,count m y := by
  have h (b : ℕ) (_ : b∈range d) :
      ((part m d b).card:ℝ)^2 ≤ ∑ y∈strip m d,
        (((work m y).filter fun q => q%d=b).card:ℝ) := by exact_mod_cast part_sum m d b
  have hs := sum_le_sum h
  rw [sum_comm (s:=range d) (t:=strip m d)] at hs
  simp only [parts _ hd] at hs
  have hc := sq_sum_le_card_mul_sum_sq (s:=range d) (f:=fun b => ((part m d b).card:ℝ))
  rw [card_range] at hc
  have he : ∑ b∈range d,((part m d b).card:ℝ) = (labels m).card := parts _ hd
  rw [he] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg d))

lemma strip_size (hm : d ≤ m) :
    d * (strip m d).card ≤ 3*m := by
  have hc : (strip m d).card ≤ (range (2*m/d+1)).card := by
    refine card_le_card_of_injOn (fun y => y/d) ?_ ?_
    · intro y hy
      have hv := mem_range.mp (mem_filter.mp hy).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    intro x hx y hy h
    have ha := (mem_filter.mp hx).2
    have hb := (mem_filter.mp hy).2
    change x/d=y/d at h
    have hv := Nat.mod_add_div x d
    rw [h,ha,←hb,Nat.mod_add_div] at hv
    exact hv.symm
  rw [card_range] at hc
  have ht := Nat.mul_le_mul_left d hc
  rw [Nat.mul_add,mul_one,mul_comm d (2*m/d)] at ht
  have := Nat.div_mul_le_self (2*m) d
  omega

#print axioms mass_joint
#print axioms strip_size
end
end Barycenter.RowEight
