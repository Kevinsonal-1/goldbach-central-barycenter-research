import DenseRows
namespace Barycenter.ShiftMatrix.Dense
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped ComplexConjugate
variable {Q : ℕ → Prop} {a b u v q r y j h : ℕ} {M P : Finset ℕ}

open Diagonal (heads)

lemma retained_parent (hn : strip t n) (hp : p∈heads (6*t) n)
    (hl : p∉lost t n) (he : e ≤ 1) :
    p∈choices Nat.Prime t n (p%3) e := by
  obtain ⟨hm,h₀,h₁,h₂⟩ := mem_filter.mp hp
  have := mem_Icc.mp hm
  have := hn.1
  have := hn.2.1
  have hp' : p∈columns t := mem_Icc.mpr (by omega)
  have hn' : n∈rows t := mem_Icc.mpr (by omega)
  have hb : p∈block Nat.Prime t n (p%3) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hp',h₁,rfl⟩,h₀,h₂⟩
  by_contra h
  let j := lane (n%3) (p%3)
  have hj : j ≤ 4 := (lane_bounds _ _).2
  have hf : failed t e j n p := ⟨hn,hb,rfl,h⟩
  have hs : (n,p)∈bad t e j :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hn',hp'⟩,hf⟩
  apply hl
  refine mem_inter.mpr ⟨hp,mem_filter.mpr ⟨hp',mem_biUnion.mpr ⟨(e,j),?_,hs⟩⟩⟩
  exact mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩

/-- Outside two logarithmically small exceptional sets, both branches succeed
    on the same parent and with the same shift. Both child pairs are central. -/
theorem simultaneous_rows (hs : Transfer.IntervalEstimate) (A b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((exceptional t b).card:ℝ)*(log t)^A ≤ t ∧
    ∀ n : ℕ, 35*t ≤ 4*n → n ≤ 9*t → Even n → n∉exceptional t b →
      (t:ℝ) ≤ 16 * (heads (6*t) n).card * (log t)^2 ∧
      ∃ T ⊆ heads (6*t) n, (T.card:ℝ)*(log t)^b ≤ (heads (6*t) n).card ∧
        ∀ p∈heads (6*t) n, p∉T →
          Pair n p ∧ Mid n p ∧ n<2*p ∧
          ∃ j : ℕ, 2 ≤ j ∧ j ≤ 4 ∧ ∀ e : ℕ, e ≤ 1 →
            Child n e p ∧ Child n e (n-p) ∧ Evidence t n p e j := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [exceptional_bound hs A b,choice_info,eventually_ge_atTop (32:ℕ),
    hg.eventually_ge_atTop 16] with t h hi ht hg'
  refine ⟨h,?_⟩
  intro n h₁ h₂ he hn
  have hstrip : strip t n := ⟨h₁,h₂,he⟩
  have hh := lost_bound ht hg' hstrip hn
  refine ⟨hh.1,lost t n,inter_subset_left,hh.2,?_⟩
  intro p hp hl
  have hi' (e : ℕ) (he : e ≤ 1) := hi Nat.Prime n hstrip (p%3) e he
    p (retained_parent hstrip hp hl he)
  obtain ⟨h₃,h₄,h₅,hm,hu,_⟩ := hi' 0 (by decide)
  have hj := lane_bounds (n%3) (p%3)
  exact ⟨⟨h₃,h₄,h₅⟩,hm,hu,_,hj.1,hj.2,fun e he' => (hi' e he').2.2.2.2.2⟩

#print axioms retained_parent
#print axioms simultaneous_rows
end
end Barycenter.ShiftMatrix.Dense
