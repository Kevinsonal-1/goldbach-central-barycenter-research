import ExactFlowStep
import Alignment
namespace Barycenter.ExactFlow
open Finset Real Filter Spectrum BaryAverage Shadow P2Rows
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 4096
variable {t X m n p q i j k e a b c d v : ℕ} {σ τ : Bits} {M : Mask}


def ordered (s : ℕ) :=
  32768≤ s ∧ threshold s ∧ ∀ i∈Shadow.block s, i∉holes s → full s i

def finalRange (t : ℕ) := ∀ s≥t, ordered s

theorem final_event : ∀ᶠ t : ℕ in atTop, finalRange t := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_threshold.and full_event)
  filter_upwards [eventually_ge_atTop (N+32768)] with t ht s hs
  exact ⟨by omega,hN s (by omega)⟩

def unbroken (t i : ℕ) (σ : Bits) :=
  binary σ ∧ ∀ k, branch i σ k ∈ Shadow.block (scale t k) ∧
    full (scale t k) (branch i σ k) ∧ threshold (scale t k) ∧ 32768 ≤ scale t k

lemma on_path (hr : finalRange t) (hi : i∈Shadow.block t) (hs : binary σ)
    (hv : Shadow.clear holes t i σ) : unbroken t i σ := by
  refine ⟨hs,fun k => ?_⟩
  have hh := hr (scale t k) (Nat.le_mul_of_pos_left _ (by positivity))
  have hk := branch_block hi hs k
  exact ⟨hk,hh.2.2 _ hk (hv k),hh.2.1,hh.1⟩

def path (t i p : ℕ) (σ : Bits) : ℕ → ℕ
  | 0 => p
  | k+1 => pick (scale t k) (branch i σ k) (path t i p σ k) (σ k)

lemma full_child (h : unbroken t i σ) (k : ℕ) :
    full (2*scale t k) (2*branch i σ k+σ k) := by
  have hh := (h.2 (k+1)).2.1
  rwa [scale_succ,branch] at hh

lemma kept (h : unbroken t i σ) (hp : p∈live t i) (k : ℕ) :
    path t i p σ k ∈ live (scale t k) (branch i σ k) := by
  induction k with
  | zero => simpa only [path,branch,scale,pow_zero,one_mul] using hp
  | succ k ih =>
    rw [path,branch,scale_succ]
    exact (step (h.2 k).2.2.1 (h.2 k).1 ih (h.1 k) (full_child h k)).1

theorem prime_steps (h : unbroken t i σ) (hp : p∈live t i) (k : ℕ) :
    let s := scale t k
    let n := 2*branch i σ k
    let m := 2*branch i σ (k+1)
    let x := path t i p σ k
    let q := path t i p σ (k+1)
    8*s ≤ n ∧ n < 10*s ∧ 262144 ≤ n ∧ Even n ∧
    m=2*n+2*σ k ∧ σ k ≤ 1 ∧ Pair n x ∧ Mid n x ∧ Pair m q ∧ Mid m q ∧
    ∃ r, Pair m r ∧ q≠r ∧ Nat.dist (q+r) (4*x+2*σ k)≤2 ∧
      (σ k=0 ∨ n%3≠0 → q+r=4*x+2*σ k) := by
  dsimp only
  have hk := h.2 k
  have hu := mem_Ico.mp hk.1
  have hs := hk.2.2.2
  have ih := kept h hp k
  obtain ⟨hx,hm,_⟩ := live_info ih
  have hh := step hk.2.2.1 hk.1 ih (h.1 k) (full_child h k)
  rw [path,branch]
  exact ⟨by omega,by omega,by omega,even_two_mul _,by omega,h.1 k,hx,hm,hh.2⟩

lemma live_nonempty (ht : 0<t) (hf : full t i) : (live t i).Nonempty := by
  by_contra h
  have hn := hf.2
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hn
  exact hn.not_gt (Nat.cast_pos.mpr ht)

#print axioms prime_steps
#print axioms final_event
end
end Barycenter.ExactFlow
