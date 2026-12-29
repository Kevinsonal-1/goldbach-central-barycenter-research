import SharedState
namespace Barycenter.Forest
open Finset Real Filter Shadow P2Rows Barycenter.Alignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {D : SetN} {t i j k r a b c d v u : ℕ} {E σ τ : Bits} {M : Mask} {X : Finset ℕ}

def synchronized (P : Paths) (b c t : ℕ) (G : Finset ℕ) :=
  ∀ X ⊆ G, X.Nonempty → (X.card:ℝ) ≤ (log t)^c →
    ∀ M : Mask, allowed M b t → ∀ E : Bits, binary E →
      ∃ x : Bits, binary x ∧ ∀ σ : Bits, follows M x σ →
        accurate M E σ ∧ ∀ i∈X, P t i σ

theorem join_roots (hD : Sparse 1 D) (P : Paths) (a b c : ℕ)
    (hP : ∀ᶠ t : ℕ in atTop, ∀ i∈block t, ∀ σ : Bits, binary σ →
      Shadow.clear D t i σ → P t i σ) :
    ∀ᶠ t : ℕ in atTop, ∃ G ⊆ block t,
      ((block t \ G).card:ℝ)*(log t)^a ≤ t ∧ synchronized P b c t G := by
  filter_upwards [sparse_fence hD (b+c+3) a,eventually_ge_atTop (1:ℕ),
    log_event 4,hP] with t hs ht hl hp
  rw [pow_one] at hs
  let G := block t \ fence D (b+c+3) t
  have hg : G ⊆ block t := sdiff_subset
  refine ⟨G,hg,?_,?_⟩
  · have hh : block t \ G ⊆ fence D (b+c+3) t := by
      intro i hi
      obtain ⟨hi,h⟩ := mem_sdiff.mp hi
      by_contra hc
      exact h (mem_sdiff.mpr ⟨hi,hc⟩)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hh))
      (pow_nonneg (log_natCast_nonneg t) a)).trans hs
  intro X hx hx' hc M hm E he
  have hi := Subset.trans hx hg
  obtain ⟨x,hb,hh⟩ := shared (D:=D) ht hl hx' hi hc
    (fun _ h => (mem_sdiff.mp (hx h)).2) hm he
  refine ⟨x,hb,fun σ hσ => ⟨(hh σ hσ).1,fun i h =>
    hp i (hi h) σ (fun k => (hσ k).1) ((hh σ hσ).2 i h)⟩⟩

theorem same_routes (v u d a b c : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ G ⊆ block t,
      ((block t \ G).card:ℝ)*(log t)^a ≤ t ∧ synchronized (reliable v u d) b c t G := by
  apply join_roots (sparse_layers (Routes.sparse_blocked v) u (d+2))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Routes.field_event v)
  filter_upwards [eventually_ge_atTop (N+1),log_event 4] with t ht hl i hi σ hs hh
  exact reliable_at (by omega) hl hi (fun s hu => hN s (by omega)) hs hh

theorem same_primes (h : Transfer.IntervalEstimate) (a b c : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ G ⊆ block t,
      ((block t \ G).card:ℝ)*(log t)^a ≤ t ∧ synchronized ExactFlow.unbroken b c t G := by
  apply join_roots (ExactFlow.sparse_holes' (Transfer.dyadic_from_interval h))
  filter_upwards [ExactFlow.final_event] with t ht i hi σ hs hh
  exact ExactFlow.on_path ht hi hs hh

#print axioms join_roots
#print axioms same_routes
#print axioms same_primes
end
end Barycenter.Forest
