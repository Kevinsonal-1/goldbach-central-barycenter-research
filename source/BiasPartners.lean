import BiasRows
namespace Barycenter.Bias
open Finset Filter Real Overlap Parity
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
variable {t p s n e q : ℕ}


theorem column {ε : ℝ} (hv : 0 < ε) :
    ∃ c δ η : ℝ, 0<c ∧ 0<δ ∧ 0<η ∧ ∀ᶠ t : ℕ in atTop,
    ∃ D : Finset ℕ, (D.card:ℝ) ≤ ε*(pool t).card ∧
    ∀ p∈pool t,p∉D → ∃ A ⊆ pool t, δ*(pool t).card ≤ (A.card:ℝ) ∧
    ∀ s∈A,p≠s ∧ (p+s,p)∈Triple.actual t ∧ ∀ e : ℕ, e≤1 →
      let m := 2*(p+s)+2*e
      let y := 4*p+2*e
      S t m y ≤ (1-η)*T t m y ∧
      c*t ≤ 4*((trueSet t m y).card:ℝ)*(log t)^4 := by
  obtain ⟨c,δ,hc,hd,hh⟩ := many_partners (by positivity : 0<ε/2)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hh
  let κ := (ε/2)*(δ/2)/volume
  have hκ : 0 < κ := by have h := volume_pos;unfold κ;positivity
  have hmk : 0 < Sextet.markov κ := by
    have h := Sextet.major_pos
    unfold Sextet.markov
    positivity
  refine ⟨c,δ/2,c/(2*Sextet.markov κ),hc,by positivity,by positivity,?_⟩
  filter_upwards [compare,Sextet.typical hκ,eventually_ge_atTop (4*M+32768)]
    with t hc' hh' ht
  obtain ⟨E,hE,hE'⟩ := hh'
  have hm : M ≤ scale t := by unfold scale;omega
  obtain ⟨F,hF,hF'⟩ := hM (scale t) hm
  let B := bad t E (δ/2)
  have hB : (B.card:ℝ) ≤ ε/2*(pool t).card :=
    bad_bound (by positivity) (by positivity) hc'.1 hc'.2 hE
  have h₀ : ((F ∪ B).card:ℝ) ≤ (F.card:ℝ)+B.card := by exact_mod_cast card_union_le _ _
  change (F.card:ℝ) ≤ ε/2*(pool t).card at hF
  refine ⟨F ∪ B,by linarith only [hB,hF,h₀],fun p hp hn => ?_⟩
  have hL : ((loss t E p).card:ℝ) ≤ δ/2*(pool t).card :=
    le_of_not_gt fun h => hn (mem_union_right _ (mem_filter.mpr ⟨hp,h⟩))
  obtain ⟨A,hA,ha,hhA⟩ := hF' p hp (fun h => hn (mem_union_left _ h))
  refine ⟨A \ loss t E p,sdiff_subset.trans hA,?_,fun s hs => ?_⟩
  · have he : (A.card:ℝ) ≤ ((A \ loss t E p).card:ℝ)+(loss t E p).card := by
      exact_mod_cast card_le_card_sdiff_add_card (s:=A) (t:=loss t E p)
    change δ*(pool t).card ≤ (A.card:ℝ) at ha
    linarith only [he,ha,hL]
  obtain ⟨hs₁,hs₂⟩ := mem_sdiff.mp hs
  have hs' := hA hs₁
  have hx : (p+s,p)∉E := fun h => hs₂ (mem_filter.mpr ⟨hs',h⟩)
  have hpa := in_band (by omega : 32768≤t) hp hs'
  obtain ⟨hne,_,_,_,hk⟩ := hhA s hs₁
  refine ⟨hne,hpa,fun e he => ?_⟩
  let m := 2*(p+s)+2*e
  let y := 4*p+2*e
  have hu : T t m y*(log t)^4 ≤ Sextet.markov κ*t := by
    have h := (hE' (p+s,p) hpa hx e 3 he (by decide)).1
    unfold Sextet.choices at h
    dsimp only at h
    rw [show 4*p+2*e+2*3-6=4*p+2*e by omega] at h
    exact h
  have ht' : 32768 ≤ t := by omega
  have hl : 0 < log t := log_pos (by exact_mod_cast (show 1<t by omega))
  have hq : c*t ≤ 4*((trueSet t m y).card:ℝ)*(log t)^4 := by
    have hm' : scale t ≤ t := by unfold scale;omega
    have hx' : (t:ℝ) ≤ 4*scale t := by
      exact_mod_cast (show t ≤ 4*scale t by unfold scale;omega)
    have hz : 0<scale t := by unfold scale;omega
    have hh'' := log_le_log (by positivity) (Nat.cast_le.mpr hm' : (scale t:ℝ) ≤ t)
    have hq' := (hk e he).2.trans
      (mul_le_mul (Nat.cast_le.mpr (card_le_card (all_exact ht' hp hs' e)))
        (pow_le_pow_left₀ (log_natCast_nonneg _) hh'' 4) (by positivity) (by positivity))
    unfold m y
    linarith only [hq',mul_le_mul_of_nonneg_left hx' hc.le]
  have hb := bound_algebra hc hmk (by positivity) hq hu
  refine ⟨?_,hq⟩
  change S t m y ≤ (1-c/(2*Sextet.markov κ))*T t m y
  linarith only [hb,Parity.identity t m y]

#print axioms column
end
end Barycenter.Bias
