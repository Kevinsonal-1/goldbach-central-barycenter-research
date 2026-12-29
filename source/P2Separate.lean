import P2Collision

namespace Barycenter.P2
open Finset Real Filter Triple Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000
variable {t n p e y m : ℕ}

open AvoidTwo AbundantTwo
variable {q r d : ℕ} {S : Finset ℕ}

def separate (m q r : ℕ) :=
  q.Coprime (m-q) ∧ q.Coprime r ∧ q.Coprime (m-r) ∧
  (m-q).Coprime r ∧ (m-q).Coprime (m-r) ∧ r.Coprime (m-r)

lemma avoid_divisor (ha : 0 < modulus m y) (hl : Nat.Prime d)
    (h : ∀ l∈collisions m y, l.Coprime d) :
    ¬d ∣ m ∧ ¬d ∣ y ∧ ¬d ∣ (2*m-y) ∧ ¬d ∣ Nat.dist m y := by
  have hv : ¬ d ∣ modulus m y := by
    intro hh
    have he : d ∈ collisions m y := Nat.mem_primeFactors.mpr ⟨hl,hh,ha.ne'⟩
    exact (hl.coprime_iff_not_dvd.mp <| h d he) dvd_rfl
  unfold modulus at hv
  simp only [hl.dvd_mul,not_or] at hv
  exact ⟨hv.1.1.1,hv.1.1.2,hv.1.2,hv.2⟩

lemma safe_separate (hq : q ∈ tickets t m y) (hs : safe m y q (S ∪ collisions m y))
    (h : y≠m) : separate m q (y-q) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := AvoidTwo.ticket_data (t:=t) (m:=m) (y:=y) (q:=q) hq
  have ha := modulus_pos (by have := h₄.pos;omega : 0<y) (by omega) h
  have hu (l : ℕ) (hl : l∈collisions m y) := hs l (mem_union_right _ hl)
  obtain ⟨ha₁,ha₂,_,ha₃⟩ := avoid_divisor ha h₄ (fun l hl => (hu l hl).1)
  obtain ⟨_,_,hb₁,hb₂⟩ := avoid_divisor ha h₅ (fun l hl => (hu l hl).2.1)
  have hc := (avoid_divisor ha h₆ (fun l hl => (hu l hl).2.2.1)).1
  unfold separate
  rw [h₄.coprime_iff_not_dvd,h₄.coprime_iff_not_dvd,h₄.coprime_iff_not_dvd,
      h₅.coprime_iff_not_dvd,h₅.coprime_iff_not_dvd,h₆.coprime_iff_not_dvd]
  have hv {l a b : ℕ} (h₁ : l∣a) (h₂ : l∣b) : l ∣ Nat.dist a b :=
    dvd_add (Nat.dvd_sub h₁ h₂) (Nat.dvd_sub h₂ h₁)
  refine ⟨fun hh => ha₁ ?_,fun hh => ha₂ ?_,fun hh => ha₃ ?_,fun hh => hb₂ ?_,fun hh => hb₁ ?_,
    fun hh => hc ?_⟩
  · exact (show q ∣ q+(m-q) from dvd_add dvd_rfl hh).trans (dvd_of_eq (by omega))
  · exact (show q ∣ q+(y-q) from dvd_add dvd_rfl hh).trans (dvd_of_eq (by omega))
  · exact (hv (dvd_refl q) hh).trans (dvd_of_eq (by unfold Nat.dist;omega))
  · exact (hv (dvd_refl (m-q)) hh).trans (dvd_of_eq (by unfold Nat.dist;omega))
  · exact (show m-q ∣ m-q+(m-(y-q)) from dvd_add dvd_rfl hh).trans (dvd_of_eq (by omega))
  · exact (show y-q ∣ y-q+(m-(y-q)) from dvd_add dvd_rfl hh).trans (dvd_of_eq (by omega))

def excellent (t m y : ℕ) (S : Finset ℕ) :=
  (tickets t m y).filter fun q =>
    separate m q (y-q) ∧ splitPrime (m-(y-q)) ∧ safe m y q S

lemma excellent_le (h : y≠m) (S : Finset ℕ) :
    (cleanTickets t m y (S ∪ collisions m y)).card ≤
      (excellent t m y S).card + (tickets t m y \ distinctFactors t m y).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro q hq
  obtain ⟨hu,hv⟩ := mem_filter.mp hq
  by_cases he : q ∈ distinctFactors t m y
  · refine mem_union_left _ (mem_filter.mpr ⟨hu,safe_separate hu hv h,?_,
      fun l hl => hv l (mem_union_left _ hl)⟩)
    have h₀ := AvoidTwo.ticket_data (t:=t) (m:=m) (y:=y) (q:=q) hu
    exact split_of_nonsquare h₀.2.2.2.2.2.2 (mem_filter.mp he).2
  exact mem_union_right _ (mem_sdiff.mpr ⟨hu,he⟩)

#print axioms safe_separate
#print axioms excellent_le
end
end Barycenter.P2
