import ExactFlowPath
namespace Barycenter.ExactFlow
open Finset Real Filter Spectrum BaryAverage Shadow P2Rows
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 4096
variable {t X m n p q i j k e a b c d v : ℕ} {σ τ : Bits} {M : Mask}

open Barycenter.Alignment

def richRoot (b t i : ℕ) :=
  full t i ∧ (live t i).Nonempty ∧
  ∀ M : Mask, allowed M b t → ∀ E : Bits, binary E →
    ∃ x : Bits, binary x ∧ ∀ σ : Bits, follows M x σ → accurate M E σ ∧ unbroken t i σ

lemma at_root (ht : 1≤t) (hl : 4 ≤ log t) (hr : finalRange t)
    (hi : i∈Shadow.block t) (hv : i∉ fence holes (b+3) t) : richRoot b t i := by
  have hh : i∉holes t := light_safe (light_start hi hv)
    (by rw [card_singleton,Nat.cast_one];exact one_le_pow₀ (by linarith only [hl]))
    (mem_singleton_self _)
  have hf := (hr t le_rfl).2.2 i hi hh
  refine ⟨hf,live_nonempty ht hf,?_⟩
  intro M hm E he
  refine ⟨guide holes M E (b+3) t i,guide_binary he holes M (b+3) t i,?_⟩
  intro σ hσ
  exact ⟨guide_accuracy hi hv he hσ,on_path hr hi (fun k => (hσ k).1)
    (guide_clear hl hi hv he hm hσ)⟩

theorem typical_roots (u : DyadicUniformity) (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((fence holes (b+3) t).card:ℝ)*(log t)^a ≤ t ∧
      ∀ i∈Shadow.block t, i∉ fence holes (b+3) t → richRoot b t i := by
  filter_upwards [sparse_fence (sparse_holes' u) (b+3) a,final_event,
    eventually_ge_atTop 1,P2Rows.log_event 4] with t he hr ht hl
  rw [pow_one] at he
  exact ⟨he,fun _ hi hv => at_root ht hl hr hi hv⟩

theorem near_even (u : DyadicUniformity) (a b : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ i∈Shadow.block (n/8), (Nat.dist n (2*i):ℝ)*(log n)^a ≤ n ∧ richRoot b (n/8) i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((sparse_near (sparse_fence (sparse_holes' u) (b+3)) a).and (typical_roots u a b))
  filter_upwards [eventually_ge_atTop (8*N+64)] with n ht he
  rw [Nat.even_iff] at he
  have hi : n/2 ∈ Shadow.block (n/8) := mem_Ico.mpr ⟨by omega,by omega⟩
  have hn := hN (n/8) (by omega)
  obtain ⟨j,hj,hv,hd⟩ := hn.1 _ hi
  rw [show 2*(n/2) = n by omega] at hd
  exact ⟨j,hj,hd,hn.2.2 j hj hv⟩

theorem follow_prefix {h : ℕ} {E : Bits} (ht : 1 ≤ t) (ha : richRoot b t i)
    (hh : (2:ℝ)^h ≤ (log t)^b) (he : binary E) :
    ∃ σ : Bits, binary σ ∧ shadows h E σ ∧ unbroken t i σ := by
  obtain ⟨x,hx,hdata⟩ := ha.2.2 _ (first_allowed ht hh) E he
  let σ := overwrite (first h) x E
  have hs := overwrite_ok hx he (first h)
  obtain ⟨h₁,h₂⟩ := hdata _ hs
  refine ⟨σ,fun k => (hs k).1,⟨?_,?_⟩,h₂⟩
  · intro k hk
    simp only [σ,overwrite,first,decide_eq_true_eq,hk,ite_true]
  intro k
  simpa only [unmasked,suffix_hits] using h₁ k

#print axioms typical_roots
#print axioms near_even
#print axioms follow_prefix
end
end Barycenter.ExactFlow
