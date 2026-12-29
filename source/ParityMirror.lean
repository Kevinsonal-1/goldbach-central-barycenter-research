-- Mirror overlaps identify true labels with an exact intersection.
import ParityPoint
namespace Barycenter.Parity
open Finset Real Filter Triple AbundantTwo Chen
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {t m n y q r s p u e j : ℕ} {w : ℕ → ℝ}


def overlap (t u m y : ℕ) := (tickets t m y).filter fun q =>
  m-q ∈ tickets u m (2*m-y)

lemma reflected (h : q∈tickets t m y) :
    m-q ∈ tickets u m (2*m-y) ↔
      (fourth m y q).Prime ∧ u < (y-q)^12 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := ticket_info h
  have hq := h₁.1
  have hx : 2*m-y-(m-q)=fourth m y q := by unfold fourth;omega
  have hy : fourth m (2*m-y) (m-q) = y-q := by
    unfold fourth at *
    omega
  constructor
  · intro hh
    obtain ⟨_,_,hp,_,_,_,hs⟩ := ticket_info hh
    rw [hx] at hp
    rw [hy] at hs
    exact ⟨hp,hs.2.2 (y-q) h₃ (dvd_refl _)⟩
  rintro ⟨hp,hu⟩
  have hr : Pair m (y-q) := ⟨h₂,h₃,hp⟩
  refine ticket_of_primes (pair_flip h₁) (pair_flip hr) (by omega) (mid_flip h₅) (by omega) ?_
  rw [Nat.sub_sub_self h₂.le]
  exact hu

theorem exact_overlap (t m y : ℕ) : overlap t 0 m y = trueSet t m y := by
  ext q
  simp only [overlap,trueSet,mem_filter]
  constructor
  · exact fun h => ⟨h.1,((reflected h.1).mp h.2).1⟩
  rintro ⟨h,hp⟩
  exact ⟨h,(reflected h).mpr ⟨hp,pow_pos (ticket_info h).2.2.1.pos _⟩⟩

theorem mirror_identity (t m y : ℕ) :
    2 * ((overlap t 0 m y).card:ℝ) = T t m y - S t m y := by
  rw [exact_overlap,identity]

theorem lost_mirror (t u m y : ℕ) :
    (trueSet t m y \ overlap t u m y).card^12 ≤ u := by
  let H := trueSet t m y \ overlap t u m y
  change H.card^12 ≤ u
  have h (a : ℕ) (ha : a∈H) : 0 < y-a ∧ a ≤ y ∧ (y-a)^12 ≤ u := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    have hv := ticket_info h₃
    exact ⟨hv.2.2.1.pos,by omega,le_of_not_gt fun hn =>
      h₂ (mem_filter.mpr ⟨h₃,(reflected h₃).mpr ⟨h₄,hn⟩⟩)⟩
  rcases H.eq_empty_or_nonempty with h₀|h₀
  · simp [h₀]
  obtain ⟨a,ha,hm⟩ := exists_max_image H (fun x => y-x) h₀
  have hh : H.card ≤ (Ioc 0 (y-a)).card := by
    apply card_le_card_of_injOn (fun x => y-x)
    · exact fun x hx => mem_Ioc.mpr ⟨(h x hx).1,hm x hx⟩
    intro x hx z hz he
    have := (h x hx).2.1
    have := (h z hz).2.1
    change y-x = y-z at he
    omega
  rw [Nat.card_Ioc,Nat.sub_zero] at hh
  exact (Nat.pow_le_pow_left hh 12).trans (h a ha).2.2

theorem mirror_gap : S t m y < T t m y ↔
    ∃ q∈tickets t m y,m-q∈tickets 0 m (2*m-y) := by
  rw [gap_set,←exact_overlap]
  simp only [overlap,Finset.Nonempty,mem_filter]

theorem mirror_symmetry (t u m y : ℕ) (hy : y ≤ 2*m) :
    (overlap t u m y).card = (overlap u t m (2*m-y)).card := by
  apply card_bij' (fun q _ => m-q) (fun q _ => m-q)
  · intro q hq
    obtain ⟨ha,hb⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨hb,?_⟩
    rwa [Nat.sub_sub_self (ticket_info ha).1.1.le,Nat.sub_sub_self hy]
  · intro q hq
    obtain ⟨ha,hb⟩ := mem_filter.mp hq
    rw [Nat.sub_sub_self hy] at hb
    refine mem_filter.mpr ⟨hb,?_⟩
    rwa [Nat.sub_sub_self (ticket_info ha).1.1.le]
  · exact fun _ hq => Nat.sub_sub_self (ticket_info (mem_filter.mp hq).1).1.1.le
  exact fun _ hq => Nat.sub_sub_self (ticket_info (mem_filter.mp hq).1).1.1.le

#print axioms reflected
#print axioms exact_overlap
#print axioms mirror_identity
#print axioms lost_mirror
#print axioms mirror_gap
#print axioms mirror_symmetry
end
end Barycenter.Parity
