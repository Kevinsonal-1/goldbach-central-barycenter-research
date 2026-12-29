import PrimeSwitch
import Alignment
namespace Barycenter.Routes
open Finset Real Filter Shadow P2Rows
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {t n m p q i j k e b c d a v u y z : ℕ} {σ τ : Bits} {M : Mask}

open Barycenter.Alignment

def alignedFour (v b c d t i : ℕ) :=
  ∀ M : Mask, allowed M b t → ∀ E : Bits, binary E →
  ∃ x : Bits, binary x ∧ ∀ σ : Bits, follows M x σ →
    accurate M E σ ∧ ∀ τ : Bits, binary τ → changes t c d σ τ →
    ∀ j : ℕ, (Nat.dist i j:ℝ) ≤ (log t)^c →
      twoModes v c t j τ

theorem align_four (ht : 1 ≤ t) (hl : 4 ≤ log t) (hr : ∀ s≥t, fieldReady v s)
    (hi : i∈block t) (hv : i∉excluded v (b+3) c d t) : alignedFour v b c d t i := by
  let D := layers c (blocked v) (d+2)
  have hv' : i∉D t := light_safe (light_start (D:=D) (b:=b+3) hi hv)
    (by rw [card_singleton,Nat.cast_one];exact one_le_pow₀ (by linarith only [hl]))
    (mem_singleton_self _)
  intro M hm E he
  refine ⟨guide D M E (b+3) t i,guide_binary he D M (b+3) t i,?_⟩
  intro σ hσ
  refine ⟨guide_accuracy (D:=D) (b:=b+3) hi hv he hσ,?_⟩
  intro τ hτ hd j hj
  have h₁ : Shadow.clear D t i σ := guide_clear hl hi hv he hm hσ
  have h₂ : Shadow.clear (layers c (blocked v) (d+1)) t j σ := relocate ht hl hj h₁
  have h₃ := patches_safe ht hl (fun k => (hσ k).1) hd h₂
  obtain ⟨h₄,_⟩ := quiet_both ht hl hi (skip_extra (d:=d+1) hv') hj
  exact together hr hτ (zone_joint ht hl h₄ hτ h₃)

theorem almost_every (a v b c d : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((excluded v (b+3) c d t).card:ℝ)*(log t)^a ≤ t ∧
      ∀ i∈block t, i∉excluded v (b+3) c d t → alignedFour v b c d t i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (field_event v)
  filter_upwards [excluded_sparse v (b+3) c d a,eventually_ge_atTop (N+1),log_event 4]
    with t he ht hl
  rw [pow_one] at he
  exact ⟨he,fun _ hi hv => align_four (by omega) hl (fun s hs => hN s (by omega)) hi hv⟩

theorem near_even (a v b c d : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ i∈block (n/8), (Nat.dist n (2*i):ℝ)*(log n)^a ≤ n ∧ alignedFour v b c d (n/8) i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((sparse_near (excluded_sparse v (b+3) c d) a).and (almost_every a v b c d))
  filter_upwards [eventually_ge_atTop (8*N+64)] with n ht he
  rw [Nat.even_iff] at he
  have hi : n/2 ∈ block (n/8) := mem_Ico.mpr ⟨by omega,by omega⟩
  have hn := hN (n/8) (by omega)
  obtain ⟨j,hj,hv,hd⟩ := hn.1 _ hi
  rw [show 2*(n/2) = n by omega] at hd
  exact ⟨j,hj,hd,hn.2.2 j hj hv⟩

theorem exact_prefix {h : ℕ} {E : Bits} (ht : 1 ≤ t) (ha : alignedFour v b c d t i)
    (hh : (2:ℝ)^h ≤ (log t)^b) (he : binary E) :
    ∃ σ : Bits, binary σ ∧ shadows h E σ ∧
      ∀ j : ℕ, (Nat.dist i j:ℝ) ≤ (log t)^c → twoModes v c t j σ := by
  obtain ⟨x,hx,hdata⟩ := ha _ (first_allowed ht hh) E he
  let σ := overwrite (first h) x E
  have hs := overwrite_ok hx he (first h)
  obtain ⟨h₁,h₂⟩ := hdata _ hs
  have hv : binary σ := fun k => (hs k).1
  refine ⟨σ,hv,⟨?_,?_⟩,h₂ σ hv (changes.same d σ)⟩
  · intro k hk
    simp only [σ,overwrite,first,decide_eq_true_eq,hk,ite_true]
  intro k
  simpa only [unmasked,suffix_hits] using h₁ k

#print axioms almost_every
#print axioms near_even
#print axioms exact_prefix
end
end Barycenter.Routes
