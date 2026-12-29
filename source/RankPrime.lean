-- Parity saving on dense masks of low complex rank.
-- Partial result. Compile RectPrime first.
import RectPrime

-- RectEnergy
namespace Barycenter.Rect
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000
variable {i j t a z w v b u R D E n m y q N k : ℕ} {M Y S : Finset ℕ} {F : Finset (ℕ × ℕ)}
variable {f g A B : ℕ → ℂ} {H L : ℝ}

def energy (A : ℕ → ℂ) (M : Finset ℕ) := ∑ x∈M, ‖A x‖^2
lemma skew_energy_bound (hn : 0 < N) (hM : M ⊆ Icc 1 N) (hY : Y ⊆ Icc 1 N)
    (hm : ∀ m∈M,m+q ∈ Icc 1 N)
    (hy : ∀ y∈Y, ∀ s∈S,y+s ∈ Icc 1 N)
    (hh : ∀ m∈M, ∀ y∈Y, m+q-y ∈ S ∧ y ≤ m+q)
    (ha : energy A M ≤ N*L^2) (hb : energy B Y ≤ N*L^2) (hH : 0 ≤ H)
    (hf : ∀ α : ℝ, ‖expSum f S α‖ ≤ H) :
    ‖skew M Y q A B f‖ ≤ (N:ℝ)*L^2*H := by
  have he : ∑ a∈Icc 1 N, ‖expSum (fun m => conj (A m)) M ((a:ℝ)/N)‖^2 ≤ ((N:ℝ)*L)^2 := by
    rw [fourier_energy hM,mul_pow,sq (N:ℝ),mul_assoc]
    simp only [RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have ht : ∑ a∈Icc 1 N, ‖expSum B Y ((a:ℝ)/N)‖^2 ≤ ((N:ℝ)*L)^2 := by
    rw [fourier_energy hY,mul_pow,sq (N:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
  rw [← Complex.norm_natCast,← norm_mul,skew_eq hm hy hh,Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ?_
  let F (a : ℕ) := ‖expSum (fun m => conj (A m)) M ((a:ℝ)/N)‖
  let G (a : ℕ) := ‖expSum B Y ((a:ℝ)/N)‖
  refine le_trans (b:=∑ a∈Icc 1 N, (F a^2+G a^2)/2*H) (sum_le_sum (fun a _ => ?_)) ?_
  · simp only [norm_mul, RCLike.norm_conj, norm_e,mul_one]
    exact mul_le_mul (by unfold F G;nlinarith only [sq_nonneg (F a-G a)]) (hf _) (norm_nonneg _)
      (by positivity)
  rw [← sum_mul,← sum_div,sum_add_distrib]
  unfold F G
  linarith only [mul_le_mul_of_nonneg_right he hH,mul_le_mul_of_nonneg_right ht hH]

lemma combine_energy (he : energy A M ≤ N) (hb : small M B L) :
    energy (fun i => A i * B i) M ≤ (N:ℝ)*L^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (sq_nonneg L))
  unfold energy
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb i hi) 2) (by positivity)
end
end Barycenter.Rect

-- RectFactors
namespace Barycenter.Rect
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000
variable {i j t a z w v b u R D E n m y q N k : ℕ} {M Y S : Finset ℕ} {F : Finset (ℕ × ℕ)}
variable {f g A B : ℕ → ℂ} {H L : ℝ}

def mask (F : Finset (ℕ × ℕ)) (m y : ℕ) : ℂ :=
  if (m,y) ∈ F then 1 else 0

def col (F : Finset (ℕ × ℕ)) (M : Finset ℕ) (y : ℕ) : EuclideanSpace ℂ M :=
  WithLp.toLp 2 fun m => mask F m y

def space (F : Finset (ℕ × ℕ)) (M : Finset ℕ) :=
  Submodule.span ℂ (Set.range (col F M))

abbrev maskRank (F : Finset (ℕ × ℕ)) (M : Finset ℕ) := Module.finrank ℂ (space F M)

def elt (F : Finset (ℕ × ℕ)) (M : Finset ℕ) (y : ℕ) : space F M :=
  ⟨col F M y,Submodule.subset_span (Set.mem_range_self y)⟩

lemma col_bound (F : Finset (ℕ × ℕ)) (hm : M.card ≤ N) (y : ℕ) : ‖elt F M y‖ ≤ √(N:ℝ) := by
  change ‖col F M y‖ ≤ _
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq]
  refine le_trans (b:=∑ _m : M,(1:ℝ)) (sum_le_sum (fun m _ => ?_)) ?_
  · change ‖mask F m y‖^2 ≤ 1
    unfold mask
    split <;> simp
  simpa using (Nat.cast_le.mpr hm : (M.card:ℝ) ≤ N)

theorem factors (F : Finset (ℕ × ℕ)) (hn : 0 < N) (hm : M.card ≤ N) (hy : Y.card ≤ N) :
    ∃ U V : Fin (maskRank F M) → ℕ → ℂ,
      (∀ i, energy (U i) M ≤ N) ∧ (∀ i,energy (V i) Y ≤ N) ∧
      ∀ m∈M, ∀ y : ℕ, mask F m y = ∑ i,U i m * V i y := by
  let b := stdOrthonormalBasis ℂ (space F M)
  let d := (√(N:ℝ):ℂ)
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hd' : ‖d‖ = √(N:ℝ) := by simp [d]
  let U := fun (i : Fin (maskRank F M)) (m : ℕ) =>
    if h : m ∈ M then d * (b i).val (⟨m,h⟩ : M) else 0
  let V := fun (i : Fin (maskRank F M)) (y : ℕ) => ⟪b i,elt F M y⟫_ℂ/d
  refine ⟨U,V,?_,?_,?_⟩
  · intro i
    have he : ∑ m : M, ‖(b i).val m‖^2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq]
      change ‖b i‖^2 = 1
      rw [b.norm_eq_one i,one_pow]
    unfold energy
    rw [sum_subtype M (fun _ => Iff.rfl : ∀ m, m∈M ↔ m∈M)]
    simp only [U,dite_eq_left (Subtype.property _),Subtype.coe_eta,norm_mul,mul_pow,hd',
      Real.sq_sqrt (Nat.cast_nonneg N)]
    rw [← mul_sum,he,mul_one]
  · intro i
    have hv (y : ℕ) : ‖V i y‖ ≤ 1 := by
      rw [show V i y=⟪b i,elt F M y⟫_ℂ/d from rfl,norm_div,hd',div_le_iff₀ (by positivity),one_mul]
      exact (norm_inner_le_norm (𝕜:=ℂ) (b i) (elt F M y)).trans (by rw [b.norm_eq_one i,one_mul];exact col_bound F hm y)
    refine le_trans (b:=∑ _∈Y,(1:ℝ)) (sum_le_sum fun y _ => ?_) ?_
    · simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hv y) 2
    simpa using (Nat.cast_le.mpr hy : (Y.card:ℝ) ≤ N)
  intro m hm' y
  let e : space F M →ₗ[ℂ] ℂ :=
    (EuclideanSpace.proj (𝕜:=ℂ) (⟨m,hm'⟩ : M)).toLinearMap.comp (space F M).subtype
  have he := congrArg e (b.sum_repr' (elt F M y))
  rw [map_sum] at he
  refine he.symm.trans (sum_congr rfl fun i _ => ?_)
  rw [map_smul]
  change ⟪b i,elt F M y⟫_ℂ * (b i).val (⟨m,hm'⟩ : M) = _
  unfold U V
  simp only [hm',↓reduceDIte]
  field_simp
end
end Barycenter.Rect

-- RectWeighted
namespace Barycenter.Rect
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000
variable {i j t a z w v b u R D E n m y q N k : ℕ} {M Y S : Finset ℕ} {F : Finset (ℕ × ℕ)}
variable {f g A B : ℕ → ℂ} {H L : ℝ}

lemma product_slice (h : Board t u (M ×ˢ Y)) (ht : 16 ≤ t)
    (hx : M.Nonempty) (hy : Y.Nonempty)
    (hq : q∈Triple.segment t u) (hf : ∀ α : ℝ, ‖expSum f (whole t) α‖ ≤ H)
    (hH : 0 ≤ H) (U V : ℕ → ℂ) (hu : energy U M ≤ (100*t:ℕ)) (hv : energy V Y ≤ (100*t:ℕ)) (z : ℕ) :
    ‖∑ x∈M ×ˢ Y, U x.1*V x.2*fourW z x.1 x.2 q f‖ ≤ (4*log t)*(100*t*(4*log t)^2*H) := by
  have hb (m : ℕ) (hm : m∈M) (y : ℕ) (hh : y∈Y) : Triple.box t u m y :=
    (h (m,y) (mem_product.mpr ⟨hm,hh⟩)).1
  obtain ⟨m₀,hm₀⟩ := hx
  obtain ⟨y₀,hy₀⟩ := hy
  have hM : M ⊆ Icc 1 (100*t) := fun m hm =>
    (mem_product.mp (h.in_grid (show (m,y₀)∈M ×ˢ Y from mem_product.mpr ⟨hm,hy₀⟩))).1
  have hY : Y ⊆ Icc 1 (100*t) := fun y hh =>
    (mem_product.mp (h.in_grid (show (m₀,y)∈M ×ˢ Y from mem_product.mpr ⟨hm₀,hh⟩))).2
  let A := fun m => U m * pwgt z (m-q)
  let B := fun y => V y * pwgt z (y-q)
  have hs := skew_energy_bound (q:=q) (by omega) hM hY (S:=whole t)
    (fun m hm => by
      have he := hb m hm y₀ hy₀
      have h₁ := he.2.2.1
      have h₂ := (inside he hq).2.1
      exact mem_Icc.mpr ⟨by omega,by omega⟩)
    (fun y hh s hss => by
      have he := hb m₀ hm₀ y hh
      have hh' := mem_Icc.mp hss
      unfold Triple.box at he
      exact mem_Icc.mpr ⟨by omega,by omega⟩)
    (fun m hm y hh => end_info (hb m hm y hh) hq)
    (A:=A) (B:=B) (L:=4*log t)
    (combine_energy hu (B:=fun m => pwgt z (m-q)) (fun m hm => psmall ht z _ (inside (hb m hm y₀ hy₀) hq).2.2.2.2.1))
    (combine_energy hv (B:=fun y => pwgt z (y-q)) (fun y hh => psmall ht z _ (inside (hb m₀ hm₀ y hh) hq).2.2.2.2.2.1)) hH hf
  have hi := psmall ht z _ (inside (hb m₀ hm₀ y₀ hy₀) hq).1
  rw [sum_product,show (∑ m∈M,∑ y∈Y, U m*V y*fourW z m y q f) = pwgt z q * skew M Y q A B f by
    simp only [fourW,skew,A,B,mul_sum]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring,norm_mul]
  push_cast at hs
  exact mul_le_mul hi hs (norm_nonneg _) ((norm_nonneg _).trans hi)


lemma product_all (h : Board t u (M ×ˢ Y)) (hx : M.Nonempty) (hy : Y.Nonempty)
    (hr : ready t a v) (U V : ℕ → ℂ) (hu : energy U M ≤ (100*t:ℕ)) (hv : energy V Y ≤ (100*t:ℕ)) (z : ℕ) :
    ‖∑ x∈M ×ˢ Y,∑ q∈Triple.segment t u, U x.1*V x.2*fourW z x.1 x.2 q (rwgt v.primesLE - pwgt v)‖ ≤
      hitPrice t a := by
  have ht := hr.1
  have hl : 0 < log t := by linarith only [hr.2.1]
  have hf (α : ℝ) : ‖expSum (rwgt v.primesLE - pwgt v) (whole t) α‖ ≤ scaleD t a := by
    unfold expSum
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
    exact hr.2.2.2.2 (32*t) (by omega) le_rfl α
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun q hq =>
    product_slice h ht hx hy hq hf (by unfold scaleD;positivity) U V hu hv z).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,show (Triple.segment t u).card=t by simp [Triple.segment]]
  rfl

end
end Barycenter.Rect

-- RectRankError
namespace Barycenter.Rect
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000
variable {i j t a z w v b u R D E n m y q N k : ℕ} {M Y S : Finset ℕ} {F : Finset (ℕ × ℕ)}
variable {f g A B : ℕ → ℂ} {H L : ℝ}

lemma rank_error (h : Board t u (M ×ˢ Y)) (hx : M.Nonempty) (hy : Y.Nonempty) (hf : F ⊆ M ×ˢ Y)
    (hr : ready t a v) (z : ℕ) :
    ‖∑ x∈F,∑ q∈Triple.segment t u,fourW z x.1 x.2 q (rwgt v.primesLE - pwgt v)‖ ≤
      (maskRank F M:ℝ)*hitPrice t a := by
  have ht := hr.1
  have hM : M ⊆ Icc 1 (100*t) := fun m hm =>
    (mem_product.mp (h.in_grid (show (m,hy.choose)∈M ×ˢ Y from mem_product.mpr ⟨hm,hy.choose_spec⟩))).1
  have hY : Y ⊆ Icc 1 (100*t) := fun y hh =>
    (mem_product.mp (h.in_grid (show (hx.choose,y)∈M ×ˢ Y from mem_product.mpr ⟨hx.choose_spec,hh⟩))).2
  obtain ⟨U,V,h₁,h₂,h₃⟩ := factors F (N:=100*t) (M:=M) (Y:=Y) (by omega)
    (by simpa [Nat.card_Icc] using card_le_card hM) (by simpa [Nat.card_Icc] using card_le_card hY)
  let Q := fun (x : ℕ × ℕ) (q : ℕ) => fourW z x.1 x.2 q (rwgt v.primesLE - pwgt v)
  have he : (∑ x∈F,∑ q∈Triple.segment t u, Q x q) =
      ∑ i,∑ x∈M ×ˢ Y,∑ q∈Triple.segment t u, U i x.1 * V i x.2 * Q x q := by
    have hh : (∑ x∈F,∑ q∈Triple.segment t u, Q x q) =
      ∑ x∈M ×ˢ Y,mask F x.1 x.2 * ∑ q∈Triple.segment t u,Q x q := by
      simp only [mask,Prod.mk.eta,ite_mul,one_mul,zero_mul,← sum_filter]
      rw [show ((M ×ˢ Y).filter (· ∈ F)) = F by
        ext x;simp only [mem_filter];exact ⟨And.right,fun h => ⟨hf h,h⟩⟩]
    rw [hh,sum_comm (s:=univ)]
    refine sum_congr rfl fun x hx => ?_
    rw [h₃ x.1 (mem_product.mp hx).1 x.2,sum_mul]
    simp only [mul_sum]
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
    product_all h hx hy hr (U i) (V i) (h₁ i) (h₂ i) z).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
end
end Barycenter.Rect

-- RectRankBound
namespace Barycenter.Rect
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000
variable {i j t a z w v b u R D E n m y q N k : ℕ} {M Y S : Finset ℕ} {F : Finset (ℕ × ℕ)}
variable {f g A B : ℕ → ℂ} {H L : ℝ}

def picked (F : Finset (ℕ × ℕ)) (t u : ℕ) := ∑ x∈F,hits t u x.1 x.2

lemma picked_lower (h : Levels t a z v) (hb : Board t u F) (hu : t ≤ u) (hu' : u ≤ 12*t) :
    (F.card:ℝ)*lossMain t z ≤
    (∑ x∈F,(trueMass u t x.1 x.2 z).val v.primesLE ∅) + toler t a := by
  have h₀ := sum_le_sum (s:=F) fun x hx =>
    true_lower (hb x hx).1 (hb x hx).2 h.hz.2.2.1 h.hc (Nat.primesLE_mono h.hi)
      (by have := h.hv.2.2.1;omega : 2 ≤ v) (Subset.refl _) le_rfl
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at h₀
  exact h₀.trans (add_le_add_right ((total_budget h.hz hu hu' h.he _ hb.in_grid).trans (budget_low h h.big)) _)

lemma picked_upper (h : Sharp t a z v) (hb : Board t u (M ×ˢ Y))
    (hx : M.Nonempty) (hy : Y.Nonempty) (hf : F ⊆ M ×ˢ Y) :
    ∑ x∈F,(trueMass u t x.1 x.2 z).val v.primesLE ∅ ≤
      (maskRank F M:ℝ)*toler t a+(picked F t u + (F.card:ℝ))*(600*(4*log t)^4/(log z)^4) := by
  let Q (f : ℕ → ℂ) := ∑ x∈F,∑ q∈Triple.segment t u, fourW z x.1 x.2 q f
  have hh : ((∑ x∈F,(trueMass u t x.1 x.2 z).val v.primesLE ∅ : ℝ):ℂ) =
      Q (rwgt v.primesLE - pwgt v) + Q (pwgt v) := by
    unfold Q
    rw [Complex.ofReal_sum,← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [rough_eq (hb x (hf hx)).1,← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp only [fourW,Pi.sub_apply,mul_sub,sub_add_cancel]
  have hs := norm_add_le (Q (rwgt v.primesLE - pwgt v)) (Q (pwgt v))
  rw [← hh,Complex.norm_real,Real.norm_eq_abs] at hs
  refine (le_abs_self _).trans (hs.trans (add_le_add
    ((rank_error hb hx hy hf h.hv z).trans (mul_le_mul_of_nonneg_left (budget_high h.big) (by positivity))) ?_))
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x hx => hits_sharp (hb x (hf hx)).1 h).trans_eq ?_)
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  rfl




theorem rank_bound (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
    ∀ M Y : Finset ℕ, Board t u (M ×ˢ Y) →
    ∀ F ⊆ M ×ˢ Y, (1+(maskRank F M:ℝ))*(t:ℝ)^2 ≤ (F.card:ℝ)*(log t)^a →
      (F.card:ℝ)*t ≤ 2000000000*(log t)^4*picked F t u := by
  filter_upwards [sharp_levels a] with t h u hu hu' M Y hb F hf hF
  obtain ⟨z,v,h⟩ := h
  have ht := h.hz.1
  have hl : 0 < log t := by linarith only [h.big.h₁]
  have hn : 0 < (F.card:ℝ) :=
    pos_of_mul_pos_left ((by positivity : 0 < (1+(maskRank F M:ℝ))*(t:ℝ)^2).trans_le hF) (by positivity)
  obtain ⟨x,hxx⟩ := card_pos.mp (by exact_mod_cast hn : 0 < F.card)
  have hx : M.Nonempty := ⟨x.1,(mem_product.mp (hf hxx)).1⟩
  have hy : Y.Nonempty := ⟨x.2,(mem_product.mp (hf hxx)).2⟩
  have hz := h.hz.2.2.1
  have hz₀ : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hz' : z ≤ t := (Nat.le_self_pow (by decide : (88:ℕ) ≠ 0) _).trans h.hz.2.2.2.1
  have hz₁ := log_le_log (by positivity : 0 < (z:ℝ)) (by exact_mod_cast hz' : (z:ℝ) ≤ t)
  have hh : (1+(maskRank F M:ℝ))*toler t a ≤ (F.card:ℝ)*t/(log t)^12 := by
    unfold toler
    rw [pow_add,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hF (by positivity : 0 ≤ (t:ℝ)*(log t)^12)]
  have ha : 0 ≤ toler t a := by unfold toler; positivity
  refine sharp_economy h.big.h₁ h.big.h₄ hz₀ hz₁ hn.le ?_
  have h₁ := picked_lower h.toLevels (show Board t u F from fun x hx => hb x (hf hx)) hu hu'
  have h₂ := picked_upper h hb hx hy hf
  unfold lossMain at h₁
  linarith only [h₁,h₂,hh,ha,mul_nonneg (Nat.cast_nonneg (maskRank F M)) ha]
end
end Barycenter.Rect

-- RectRankParity
namespace Barycenter.Rect
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000
variable {i j t a z w v b u R D E n m y q N k : ℕ} {M Y S : Finset ℕ} {F : Finset (ℕ × ℕ)}
variable {f g A B : ℕ → ℂ} {H L : ℝ}

theorem rank_parity (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
    ∀ M Y : Finset ℕ, Board t u (M ×ˢ Y) →
    ∀ F ⊆ M ×ˢ Y, (1+(maskRank F M:ℝ))*(t:ℝ)^2 ≤ (F.card:ℝ)*(log t)^a →
      (∑ x∈F,Parity.S t x.1 x.2) + (F.card:ℝ)*t/(1000000000*(log t)^4) ≤
        ∑ x∈F,Parity.T t x.1 x.2 := by
  filter_upwards [rank_bound a,eventually_ge_atTop 16] with t ht h₀ u hu hu' M Y hb F hf he
  have hh := ht u hu hu' M Y hb F hf he
  have hl := log_pos (by exact_mod_cast (by omega : 1 < t) : (1:ℝ) < t)
  have h : 2*picked F t u ≤ (∑ x∈F,Parity.T t x.1 x.2) - ∑ x∈F,Parity.S t x.1 x.2 := by
    unfold picked
    rw [mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun x hx => ?_
    rw [← Parity.identity]
    unfold hits
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card (true_in (hb x (hf hx)).1))) (by norm_num)
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (log t)^4)]

theorem failure_rank (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
    ∀ M Y : Finset ℕ, Board t u (M ×ˢ Y) →
    ∀ F ⊆ M ×ˢ Y, (∀ x∈F, (seats t u x.1 x.2) = ∅) →
      (F.card:ℝ)*(log t)^a < (1+(maskRank F M:ℝ))*(t:ℝ)^2 := by
  filter_upwards [rank_bound a,eventually_ge_atTop 16] with t ht h₀ u hu hu' M Y hb F hf he
  by_contra! hh
  have hp : 0 < (F.card:ℝ) :=
    pos_of_mul_pos_left ((by positivity : 0 < (1+(maskRank F M:ℝ))*(t:ℝ)^2).trans_le hh)
      (pow_nonneg (log_natCast_nonneg _) _)
  have h := ht u hu hu' M Y hb F hf hh
  have h₁ : picked F t u = 0 := sum_eq_zero (fun x hx => by simp [hits,he x hx])
  rw [h₁,mul_zero] at h
  exact (by positivity : 0 < (F.card:ℝ)*t).not_ge h
end
end Barycenter.Rect
#print axioms Barycenter.Rect.skew_energy_bound
#print axioms Barycenter.Rect.factors
#print axioms Barycenter.Rect.product_all
#print axioms Barycenter.Rect.rank_error
#print axioms Barycenter.Rect.rank_bound
#print axioms Barycenter.Rect.rank_parity
#print axioms Barycenter.Rect.failure_rank
