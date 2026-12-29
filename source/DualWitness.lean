import DualMoment
namespace Barycenter.DoubleRows
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}


open Overlap Quartet
variable {X q r : ℕ}

def Different (m q r : ℕ) :=
  q ≠ m-q ∧ q ≠ r ∧ q ≠ m-r ∧ m-q ≠ r ∧ m-q ≠ m-r ∧ r ≠ m-r

def rigid (n p e : ℕ) := (exactLabels n p e).filter fun q =>
  Different (2*n+2*e) q (4*p+2*e-q)

lemma rigid_info (hq : q∈rigid n p e) :
    let m := 2*n+2*e
    Pair m q ∧ Mid m q ∧ ∃ r, Pair m r ∧ q+r=4*p+2*e ∧ Different m q r := by
  obtain ⟨hq,hx⟩ := mem_filter.mp hq
  obtain ⟨ha,hb,r,hc,_,hy⟩ := exact_ok hq
  exact ⟨ha,hb,r,hc,hy,by rwa [show r=4*p+2*e-q by omega]⟩

lemma rigid_loss (hp : Pair n p) (hne : p ≠ n-p) (e : ℕ) :
    (exactLabels n p e).card ≤ (rigid n p e).card+2 := by
  let B : Finset ℕ := {n+e,4*p+2*e-(n+e)}
  have hB : B.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hs : exactLabels n p e ⊆ rigid n p e ∪ B := by
    intro q hq
    by_cases h : q∈B
    · exact mem_union_right _ h
    obtain ⟨ha,_,r,hb,hqr,hy⟩ := exact_ok hq
    have := hp.1
    have := ha.1
    have := hb.1
    simp only [B,mem_insert,mem_singleton] at h
    refine mem_union_left _ (mem_filter.mpr ⟨hq,?_⟩)
    rw [show 4*p+2*e-q=r by omega]
    exact ⟨by omega,hqr,by omega,by omega,by omega,by omega⟩
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hB _))

lemma rigid_scale : ∀ᶠ X : ℕ in atTop, 4*(log X)^4 ≤ c0 * X := by
  have hh := (isLittleO_log_rpow_rpow_atTop (4:ℝ) zero_lt_one).tendsto_div_nhds_zero
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (hh.eventually (gt_mem_nhds (show (0:ℝ)<c0/4 from div_pos c0_pos (by norm_num)))),
    eventually_ge_atTop (1:ℕ)] with X hs hx
  change (log X)^(4:ℝ)/(X:ℝ)^(1:ℝ)<c0/4 at hs
  rw [Real.rpow_one,show (4:ℝ)=((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    div_lt_iff₀ (by positivity)] at hs
  linarith

lemma frequent_rigid (hx : 0 < X) (hs : 4*(log X)^4 ≤ c0 * X)
    (hp : p∈success X n) :
    Pair n p ∧ Mid n p ∧ p ≠ n-p ∧
      ∀ e : ℕ, e ≤ 1 → Child n e p ∧ c0*X ≤ 2 * (rigid n p e).card * (log X)^4 := by
  have hw := (mem_filter.mp hp).2
  obtain ⟨_,ha,hb,hc,hd⟩ := winner_child hx c0_pos hw
  refine ⟨ha,hb,hc,?_⟩
  intro e he
  refine ⟨hd e he,?_⟩
  have h₁ : c0*X ≤ ((exactLabels n p e).card:ℝ)*(log X)^4 :=
    (mem_filter.mp hw).2.2 e he
  have h₂ : ((exactLabels n p e).card:ℝ) ≤ (rigid n p e).card+2 :=
    by exact_mod_cast rigid_loss ha hc e
  linarith only [h₁,hs,mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (log X)^4 by positivity)]

#print axioms rigid_info
#print axioms frequent_rigid
end
end Barycenter.DoubleRows
