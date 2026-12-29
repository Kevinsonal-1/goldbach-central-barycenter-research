import BiasFence
namespace Barycenter.Bias
open Finset Filter Real Overlap Parity
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
variable {t p s n e q : ℕ}


theorem launch {ε : ℝ} (hv : 0 < ε) :
    ∃ c δ η : ℝ, 0<c ∧ 0<δ ∧ 0<η ∧ ∀ C D : ℕ, ∀ᶠ t : ℕ in atTop,
    ∃ F : Finset ℕ, (F.card:ℝ) ≤ ε*(pool t).card ∧
    ∀ p∈pool t,p∉F → ∃ A ⊆ pool t, δ*(pool t).card ≤ (A.card:ℝ) ∧
    ∀ s∈A,p≠s ∧ (p+s,p)∈Triple.actual t ∧ ∀ e : ℕ, e≤1 →
      let i := p+s+e
      let y := 4*p+2*e
      S t (2*i) y ≤ (1-η)*T t (2*i) y ∧
      Shadow.changeable 2 C D (2*t) i ∧
      Shadow.resilient 2 (2*t) i ∧
      c*t ≤ 8*((actualNext t i y).card:ℝ)*(log t)^4 := by
  obtain ⟨c,δ,η,hc,hd,hh,h⟩ := column hv
  refine ⟨c,δ/2,η,hc,by positivity,hh,fun C D => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Shadow.block_changes 2 2 C D)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (P2Rows.log_event 4)
  filter_upwards [h,obstruct_bound 2 C D hd,log_gate hc,
      eventually_ge_atTop (N+L+32768)] with t ht hb hu ht'
  obtain ⟨F,hF,hF'⟩ := ht
  refine ⟨F,hF,fun p hp hf => ?_⟩
  obtain ⟨A,hA,ha,ha'⟩ := hF' p hp hf
  let U := obstruct 2 C D t p 0 ∪ obstruct 2 C D t p 1
  refine ⟨A \ U,sdiff_subset.trans hA,?_,fun s hs => ?_⟩
  · have he : (A.card:ℝ) ≤ ((A \ U).card:ℝ)+(U.card:ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card (s:=A) (t:=U)
    have hx : (U.card:ℝ) ≤ ((obstruct 2 C D t p 0).card:ℝ)+(obstruct 2 C D t p 1).card := by
      exact_mod_cast card_union_le _ _
    linarith only [he,ha,hx,hb p 0,hb p 1]
  obtain ⟨hs',hs''⟩ := mem_sdiff.mp hs
  obtain ⟨hne,hpa,hg⟩ := ha' s hs'
  refine ⟨hne,hpa,fun e he => ?_⟩
  have hs₀ : s∉obstruct 2 C D t p e := by
    intro hx
    rcases (by omega : e=0 ∨ e=1) with rfl|rfl
    · exact hs'' (mem_union_left _ hx)
    · exact hs'' (mem_union_right _ hx)
  have hw : p+s+e ∉ Shadow.avoid 2 C D (2*t) :=
    fun h₀ => hs₀ (mem_filter.mpr ⟨hA hs',h₀⟩)
  have hx := mem_Ioc.mp (mem_filter.mp hp).1
  have hx' := mem_Ioc.mp (mem_filter.mp (hA hs')).1
  unfold scale at hx hx'
  have hi : p+s+e∈Shadow.block (2*t) := mem_Ico.mpr ⟨by omega,by omega⟩
  have ha₀ := (hN (2*t) (by omega)).2 _ hi hw
  have hr := has_continuation (hL (2*t) (by omega)) ha₀
  have hv' := hg e he
  dsimp only at hv'
  rw [show 2*(p+s)+2*e=2*(p+s+e) by omega] at hv'
  exact ⟨hv'.1,ha₀,hr,retains (by omega : 2≤t) (by omega) hu hr hv'.2⟩

#print axioms launch
end
end Barycenter.Bias
