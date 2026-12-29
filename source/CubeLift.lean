import UnwrapCube
namespace Barycenter.Transfer
open Finset Filter Real Barycenter.Uniform Spectrum
open scoped Classical ArithmeticFunction.vonMangoldt Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
variable {X H J z n q : ℕ} {L δ : ℝ}


lemma cut (F : ℕ → ℝ) (J : ℕ) {k : ℕ} (h : 4*H ≤ k) :
    patch F J H k = 0 := by unfold patch;rw [ite_eq_right (by omega)]

lemma shift_sum (F : ℕ → ℝ) (H J : ℕ) (x : Spectrum.Cycle H) :
    ∑ u : Spectrum.Cycle H, ∑ v : Spectrum.Cycle H, ∑ w : Spectrum.Cycle H,
      corners (patch F J H) (slot x) (slot (x+u)) (slot (x+v)) (slot (x+w)) =
    ∑ b ∈ range (4*H), ∑ c ∈ range (4*H), ∑ d ∈ range (4*H),
      corners (patch F J H) (slot x) b c d := by
  let f := corners (patch F J H) (slot x)
  rw [slot_sum H x (fun b => ∑ v : Spectrum.Cycle H, ∑ w : Spectrum.Cycle H,
      corners (patch F J H) (slot x) b (slot (x+v)) (slot (x+w))) (by
        intro k hk; simp only [corners,cut F J hk,mul_zero,zero_mul,sum_const_zero])]
  apply sum_congr rfl
  intro b _
  rw [slot_sum H x (fun c => ∑ w : Spectrum.Cycle H,
      corners (patch F J H) (slot x) b c (slot (x+w))) (by
        intro k hk; simp only [corners,cut F J hk,mul_zero,zero_mul,sum_const_zero])]
  apply sum_congr rfl
  intro c _
  exact slot_sum H x (f b c) (by
    intro k hk; simp only [f,corners,cut F J hk,mul_zero,zero_mul])

theorem exact_lift (F : ℕ → ℝ) (H J : ℕ) :
    Uniform.cube (liftAt F J H) = integerCube F J H := by
  unfold Uniform.cube integerCube
  conv_lhs =>
    arg 2
    ext u
    rw [sum_comm]
  rw [sum_comm]
  simp_rw [unpack,shift_sum]
  have hr := slot_sum H 0 (fun a =>
    ∑ b ∈ range (4*H), ∑ c ∈ range (4*H), ∑ d ∈ range (4*H),
      corners (patch F J H) a b c d) (by
        intro k hk; simp only [corners,cut F J hk,zero_mul,sum_const_zero])
  simpa only [zero_add] using hr

theorem volume (H J : ℕ) :
    integerCube (fun _ => 1) J H ≤ (Fintype.card (Spectrum.Cycle H):ℝ)^4 := by
  have hb (i : ℤ) : patch (fun _ => 1) J H i ∈ Set.Icc (0:ℝ) 1 := by
    unfold patch
    split <;> simp
  have hh {x y : ℝ} (h : x∈Set.Icc (0:ℝ) 1) (k : y∈Set.Icc (0:ℝ) 1) :
      x*y∈Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg h.1 k.1,(mul_le_mul h.2 k.2 k.1 zero_le_one).trans_eq (one_mul _)⟩
  let R := range (4*H)
  refine le_trans (b:=∑ _∈R,∑ _∈R,∑ _∈R,∑ _∈R,(1:ℝ)) ?_ ?_
  · unfold integerCube
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ =>
      sum_le_sum fun d _ => ?_
    exact (hh (hh (hh (hb _) (hb _)) (hh (hb _) (hb _)))
      (hh (hh (hb _) (hb _)) (hh (hb _) (hb _)))).2
  · simp only [R,sum_const,nsmul_eq_mul,card_range,mul_one,ZMod.card]
    refine le_trans (b:=((4*H:ℕ):ℝ)^4) (by exact le_of_eq (by ring)) ?_
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 4*H ≤ 16*H+1 by omega)) 4

#print axioms exact_lift
#print axioms volume
end
end Barycenter.Transfer
