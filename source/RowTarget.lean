import RowMany
import RowPort
namespace Barycenter.RowEight
open Finset Filter Real
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
variable {N R t p s e x d k z m n : ℕ}

open Parity
variable {q y : ℕ}
def tags (n e k : ℕ) := (range n).filter fun p => Mid n p ∧ p ≡ n/2 [MOD k] ∧
  Strong (2*n+2*e) (4*p+2*e)

lemma locate_winner (hn : 1 ≤ n) (hev : Even n) (he : e ≤ 1)
    (hw : ∀ y∈winners (2*n+2*e) (4*k), Strong (2*n+2*e) y)
    (hy : y∈winners (2*n+2*e) (4*k)) :
    (y-2*e)/4∈tags n e k ∧ y = 4*((y-2*e)/4)+2*e := by
  have hs := hw y hy
  obtain ⟨q,hq⟩ := hs.2.1
  obtain ⟨ha,hb⟩ := target_range hq
  obtain ⟨p,hp,hyp,hpk⟩ := label_locate hev he ha hb (win_congr hy)
  have hv : (y-2*e)/4=p := by omega
  rw [hv]
  refine ⟨mem_filter.mpr ⟨mem_range.mpr ?_,hp,hpk,by rwa [←hyp]⟩,hyp⟩
  unfold Mid at hp
  omega

lemma tags_card (hn : 1 ≤ n) (hev : Even n) (he : e ≤ 1)
    (hw : ∀ y∈winners (2*n+2*e) (4*k), Strong (2*n+2*e) y) :
    (winners (2*n+2*e) (4*k)).card ≤ (tags n e k).card := by
  refine card_le_card_of_injOn (fun y => (y-2*e)/4)
    (fun _ hy => (locate_winner hn hev he hw hy).1) ?_
  intro x hx y hy h
  have ha := (locate_winner hn hev he hw hx).2
  have hb := (locate_winner hn hev he hw hy).2
  dsimp at h
  omega

theorem tag_info (hev : Even n) (hp : p∈tags n e k) :
    Mid n p ∧ p ≡ n/2 [MOD k] ∧ p ≠ n/2 ∧ Child n e p ∧
    Strong (2*n+2*e) (4*p+2*e) := by
  obtain ⟨_,ha,hb,hc⟩ := mem_filter.mp hp
  have := hc.1
  rw [Nat.even_iff] at hev
  exact ⟨ha,hb,by omega,full_child hc.2.1,hc⟩

theorem tag_gap (hp : p∈tags n e k) (ht : 4*t < 2*n+2*e) :
    S t (2*n+2*e) (4*p+2*e) < T t (2*n+2*e) (4*p+2*e) ∧
    (inflation (2*n+2*e))^2 * ((2*n+2*e:ℕ):ℝ) ≤
      24576 * (T t (2*n+2*e) (4*p+2*e) - S t (2*n+2*e) (4*p+2*e)) *
        (log (2*n+2*e:ℕ))^4 := by
  obtain ⟨_,_,_,_,ha,hb⟩ := mem_filter.mp hp
  refine ⟨gap_set.mpr (ha.mono (full_true ht)),hb.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [full_gap (y:=4*p+2*e) ht]

#print axioms tags_card
#print axioms tag_info
#print axioms tag_gap
end
end Barycenter.RowEight
