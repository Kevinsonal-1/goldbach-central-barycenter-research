import Quantitative
namespace Barycenter.Transfer
open Finset Filter Real Barycenter.Uniform Spectrum
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {X H J z n q : ℕ} {L δ : ℝ}


def patch (F : ℕ → ℝ) (J H : ℕ) (i : ℤ) : ℝ :=
  if 0 ≤ i ∧ i < 4*(H:ℤ) then F (J-H+i.toNat) else 0

/-- The four free integers are the base and the three neighboring vertices.
All other vertices are taken on the integer line, without reduction. -/
def corners (f : ℤ → ℝ) (a b c d : ℕ) :=
  (f a*f b)*(f c*f ((c:ℤ)+b-a)) *
    ((f d*f ((d:ℤ)+b-a))*(f ((d:ℤ)+c-a)*f ((d:ℤ)+c+b-2*a)))

def integerCube (F : ℕ → ℝ) (J H : ℕ) :=
  ∑ a ∈ range (4*H), ∑ b ∈ range (4*H), ∑ c ∈ range (4*H), ∑ d ∈ range (4*H),
    corners (patch F J H) a b c d

def slot (x : Spectrum.Cycle H) := (x+(H:Spectrum.Cycle H)).val

lemma slot_cast (x : Spectrum.Cycle H) :
    ((slot x:ℤ) : Spectrum.Cycle H) = x + H := by
  rw [slot,Int.cast_natCast,ZMod.natCast_zmod_val]

lemma unwrap {i : ℤ} (x : Spectrum.Cycle H)
    (hl : -8*(H:ℤ) ≤ i) (hu : i < 12*(H:ℤ))
    (hc : (i:Spectrum.Cycle H) = x + H) (F : ℕ → ℝ) (J : ℕ) :
    liftAt F J H x = patch F J H i := by
  change (if slot x < 4*H then F (J-H+slot x) else 0) = _
  have hs : slot x < 16*H+1 := (x+(H:Spectrum.Cycle H)).val_lt
  have hv := (ZMod.intCast_eq_intCast_iff_dvd_sub i (slot x) (16*H+1)).mp
    (hc.trans (slot_cast x).symm)
  unfold patch
  split_ifs with h h' h'
  · have he : i = (slot x:ℤ) := by
      rcases lt_trichotomy i (slot x:ℤ) with hh|hh|hh
      · have := Int.le_of_dvd (sub_pos.mpr hh) hv
        omega
      · exact hh
      · have hd := dvd_neg.mpr hv
        have := Int.le_of_dvd (by omega : 0 < -((slot x:ℤ)-i)) hd
        omega
    rw [he,Int.toNat_natCast]
  · by_cases hi : i<0
    · have := Int.le_of_dvd (by omega : 0 < (slot x:ℤ)-i) hv
      omega
    have := Int.le_of_dvd (by omega : 0 < -((slot x:ℤ)-i)) (dvd_neg.mpr hv)
    omega
  · have := Int.le_of_dvd (by omega : 0 < (slot x:ℤ)-i) hv
    omega
  · rfl

lemma slot_eval (F : ℕ → ℝ) (J : ℕ) (x : Spectrum.Cycle H) :
    liftAt F J H x = patch F J H (slot x) := by
  change (if slot x < 4*H then F (J-H+slot x) else 0) = _
  unfold patch
  rw [Int.toNat_natCast]
  split_ifs <;> first | rfl | omega

#print axioms unwrap
end
end Barycenter.Transfer
