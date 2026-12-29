import PrimeZone
namespace Barycenter.Routes
open Finset Real Filter Shadow P2Rows
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {t n m p q i j k e b c d a v u y z : ℕ} {σ τ : Bits} {M : Mask}


def regionFour (v c t i : ℕ) (σ : Bits) :=
  ∀ k j : ℕ, (Nat.dist (branch i σ k) j:ℝ) ≤ (log (scale t k))^c →
    ∀ e≤1, (Nat.dist (branch i σ (k+1)) (2*j+e):ℝ) ≤ (log (scale t (k+1)))^c →
      fourTargets v (scale t k) j e

def twoModes (v c t i : ℕ) (σ : Bits) :=
  secure c t i σ ∧ strongZone c t i σ ∧ regionFour v c t i σ

lemma together (hr : ∀ s≥t, fieldReady v s)
    (hs : binary σ) (h : inZone v c t i σ) : twoModes v c t i σ := by
  have hz : zone c t i σ := fun k j hj => ⟨(h k j hj).1,(h k j hj).2.1⟩
  have h₁ : ∀ s≥t, ready s := fun s ht => (hr s ht).1
  have hh := zone_healthy h₁ hs hz
  refine ⟨⟨hz,hh,fun _ hp => walk_track hh hp⟩,region h₁ hz,?_⟩
  intro k j hj e he he'
  have ha := h k j hj
  have hb := (h (k+1) (2*j+e) he').2.1
  rw [scale_succ] at hb
  have hl : t ≤ scale t k := Nat.le_mul_of_pos_left t (by positivity)
  exact (hr _ hl).2.2.2 j ha.1 ha.2.2 e he hb

def program (v b c d t i : ℕ) :=
  ∀ M : Mask, allowed M b t → ∃ x : Bits, binary x ∧
    ∀ σ : Bits, follows M x σ →
    ∀ τ : Bits, binary τ → changes t c d σ τ →
    ∀ j : ℕ, (Nat.dist i j:ℝ) ≤ (log t)^c →
      twoModes v c t j τ

theorem program_of (ht : 1≤t) (hl : 4 ≤ log t) (hr : ∀ s≥t, fieldReady v s)
    (hi : i∈block t) (hv : i∉excluded v b c d t) :
    program v b c d t i := by
  let D := layers c (blocked v) (d+2)
  have hv' : i∉D t := light_safe (light_start (D:=D) (b:=b) hi hv)
    (by rw [card_singleton,Nat.cast_one];exact one_le_pow₀ (by linarith only [hl]))
    (mem_singleton_self _)
  intro M hm
  refine ⟨base D M b t i,fun _ => pick_ok ..,?_⟩
  intro σ hσ τ hτ he j hj
  have h₁ : clear D t i σ :=
    fun k => (all_changes (D:=D) (b:=b) hi hv hm hσ k).2
  have h₂ : clear (layers c (blocked v) (d+1)) t j σ := relocate ht hl hj h₁
  have h₃ := patches_safe ht hl (fun k => (hσ k).1) he h₂
  obtain ⟨h₄,_⟩ := quiet_both ht hl hi (skip_extra (d:=d+1) hv') hj
  exact together hr hτ (zone_joint ht hl h₄ hτ h₃)

theorem common_roots (a v b c d : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((excluded v b c d t).card:ℝ)*(log t)^a ≤ t ∧
      ∀ i∈block t, i∉excluded v b c d t → program v b c d t i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (field_event v)
  filter_upwards [excluded_sparse v b c d a,eventually_ge_atTop (N+1),log_event 4]
    with t he ht hl
  rw [pow_one] at he
  exact ⟨he,fun _ hi hv => program_of (by omega) hl (fun s hs => hN s (by omega)) hi hv⟩

theorem nearby_roots (a v b c d : ℕ) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ i∈block (n/8), (Nat.dist n (2*i):ℝ)*(log n)^a ≤ n ∧ program v b c d (n/8) i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((sparse_near (excluded_sparse v b c d) a).and (common_roots a v b c d))
  filter_upwards [eventually_ge_atTop (8*N+64)] with n ht he
  rw [Nat.even_iff] at he
  have hi : n/2 ∈ block (n/8) := mem_Ico.mpr ⟨by omega,by omega⟩
  have hn := hN (n/8) (by omega)
  obtain ⟨j,hj,hv,hd⟩ := hn.1 _ hi
  rw [show 2*(n/2) = n by omega] at hd
  exact ⟨j,hj,hd,hn.2.2 j hj hv⟩

#print axioms common_roots
#print axioms nearby_roots
end
end Barycenter.Routes
