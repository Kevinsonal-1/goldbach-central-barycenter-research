-- Disjoint prime supports across any finite family of robust positions.
import P2Robust
import GreedyTwo
namespace Barycenter.P2
open Finset Real Filter Triple Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000
variable {t n p e y m : ℕ}

open AbundantTwo AvoidTwo
variable {q : ℕ} {B : Finset ℕ}

def support (m y q : ℕ) :=
  insert q (insert (m-q) (insert (y-q) (m-(y-q)).primeFactors))

def chosen (t m y q : ℕ) :=
  q∈tickets t m y ∧ separate m q (y-q) ∧ splitPrime (m-(y-q))

lemma support_info (h : chosen t m y q) :
    (support m y q).card ≤ 5 ∧ ∀ l∈support m y q,l.Prime := by
  obtain ⟨_,_,_,h₁,h₂,h₃,h₄⟩ :=
    AvoidTwo.ticket_data (q:=q) (y:=y) (m:=m) (t:=t) h.1
  have hu : (m-(y-q)).primeFactors.card ≤ 2 :=
    (List.toFinset_card_le _).trans h₄.2.1
  constructor
  · unfold support
    have h₅ := card_insert_le (y-q) (m-(y-q)).primeFactors
    have h₆ := card_insert_le (m-q) (insert (y-q) (m-(y-q)).primeFactors)
    have h₇ := card_insert_le q (insert (m-q) (insert (y-q) (m-(y-q)).primeFactors))
    omega
  intro l hl
  simp only [support,mem_insert] at hl
  rcases hl with rfl|rfl|rfl|hl
  · exact h₁
  · exact h₂
  · exact h₃
  exact Nat.prime_of_mem_primeFactors hl

lemma supported (h : safe m y q B) (hp : ∀ l∈B,l.Prime) :
    Disjoint (support m y q) B := by
  refine disjoint_left.mpr (fun l hl hb => ?_)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h l hb
  have hn {u : ℕ} (hu : l.Coprime u) : ¬ l ∣ u := (hp l hb).coprime_iff_not_dvd.mp hu
  simp only [support,mem_insert] at hl
  rcases hl with he|he|he|he
  · exact hn h₁ (dvd_of_eq he)
  · exact hn h₂ (dvd_of_eq he)
  · exact hn h₃ (dvd_of_eq he)
  exact hn h₄ (Nat.dvd_of_mem_primeFactors he)

lemma choose_off (ht : 0<t) (h : robust t m y) (hp : ∀ l∈B,l.Prime) (hb : B.card^13 ≤ t) :
    ∃ q : ℕ, chosen t m y q ∧ Disjoint (support m y q) B := by
  have hh : (excellent t m y B).Nonempty := by
    by_contra h₀
    have hu := h B hp hb
    rw [not_nonempty_iff_eq_empty.mp h₀,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hu
    exact hu.not_ge (by positivity)
  obtain ⟨q,hq⟩ := hh
  obtain ⟨hv,h₁,h₂,h₃⟩ := mem_filter.mp hq
  exact ⟨q,⟨hv,h₁,h₂⟩,supported h₃ hp⟩

theorem support_packing {ι : Type*} (ht : 0<t) (I : Finset ι) (k M Y : ι → ℕ)
    (h : ∀ i∈I, robust t (M i) (Y i)) (hk : (5*∑ i∈I,k i)^13 ≤ t) :
    ∃ f : ι → ℕ → ℕ, (∀ i∈I,∀ a < k i, chosen t (M i) (Y i) (f i a)) ∧
      ∀ i∈I,∀ a < k i,∀ j∈I,∀ b < k j,(i≠j ∨ a≠b) →
        Disjoint (support (M i) (Y i) (f i a)) (support (M j) (Y j) (f j b)) := by
  apply greedy_repeat I k (fun i => chosen t (M i) (Y i)) (fun i => support (M i) (Y i))
  · exact fun _ _ _ hx => support_info hx
  exact fun i hi _ hp hb => choose_off ht (h i hi) hp ((Nat.pow_le_pow_left hb 13).trans hk)

#print axioms support_info
#print axioms support_packing
end
end Barycenter.P2
