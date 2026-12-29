import IntegerCube
namespace Barycenter.Transfer
open Finset Filter Real Barycenter.Uniform Spectrum
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {X H J z n q : ℕ} {L δ : ℝ}


lemma unpack (F : ℕ → ℝ) (J : ℕ) (x u v w : Spectrum.Cycle H) :
    box4 (liftAt F J H) u v x * box4 (liftAt F J H) u v (x+w) =
    corners (patch F J H) (slot x) (slot (x+u)) (slot (x+v)) (slot (x+w)) := by
  unfold box4 Uniform.diff corners
  by_cases ha : slot x < 4*H
  case neg =>
    have h : patch F J H (slot x) = 0 := by unfold patch;rw [ite_eq_right (by omega)]
    rw [slot_eval F J x,h];ring
  by_cases hb : slot (x+u) < 4*H
  case neg =>
    have h : patch F J H (slot (x+u)) = 0 := by unfold patch;rw [ite_eq_right (by omega)]
    rw [slot_eval F J (x+u),h];ring
  by_cases hc : slot (x+v) < 4*H
  case neg =>
    have h : patch F J H (slot (x+v)) = 0 := by unfold patch;rw [ite_eq_right (by omega)]
    rw [slot_eval F J (x+v),h];ring
  by_cases hd : slot (x+w) < 4*H
  case neg =>
    have h : patch F J H (slot (x+w)) = 0 := by unfold patch;rw [ite_eq_right (by omega)]
    rw [slot_eval F J (x+w),h];ring
  have castsum (g t : Spectrum.Cycle H) :
      (((slot (x+g):ℤ)+slot (x+t)-slot x:ℤ):Spectrum.Cycle H) = x+g+t+H := by
    rw [Int.cast_sub,Int.cast_add,slot_cast,slot_cast,slot_cast]
    abel
  have hsum : (((slot (x+w):ℤ)+slot (x+v)+slot (x+u)-2*slot x:ℤ):Spectrum.Cycle H) =
      x+w+v+u+H := by
    rw [Int.cast_sub,Int.cast_add,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
      slot_cast,slot_cast,slot_cast,slot_cast,two_mul]
    abel
  rw [unwrap (x+v+u) (by omega) (by omega) (castsum v u),
      unwrap (x+w+u) (by omega) (by omega) (castsum w u),
      unwrap (x+w+v) (by omega) (by omega) (castsum w v),
      unwrap (x+w+v+u) (by omega) (by omega) hsum,
      slot_eval F J x,slot_eval F J (x+u),slot_eval F J (x+v),slot_eval F J (x+w)]

lemma slot_sum (H : ℕ) (x : Spectrum.Cycle H) (f : ℕ → ℝ)
    (hs : ∀ k, 4*H ≤ k → f k = 0) :
    ∑ u : Spectrum.Cycle H, f (slot (x+u)) = ∑ i ∈ range (4*H),f i := by
  rw [sum_subset (s₁:=range (4*H)) (s₂:=range (16*H+1))
      (range_mono (by omega)) (fun k _ hk => hs k (by simpa only [mem_range,not_lt] using hk))]
  refine sum_bij (fun u _ => slot (x+u)) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun u _ => mem_range.mpr (x+u+(H:Spectrum.Cycle H)).val_lt
  · intro u _ v _ he
    exact add_left_cancel (add_right_cancel (ZMod.val_injective _ he))
  · intro b hb
    refine ⟨(b:Spectrum.Cycle H)-H-x,mem_univ _,?_⟩
    rw [slot,show x+((b:Spectrum.Cycle H)-H-x)+H=(b:Spectrum.Cycle H) by abel,
      ZMod.val_natCast_of_lt (mem_range.mp hb)]

#print axioms unpack
#print axioms slot_sum
end
end Barycenter.Transfer
