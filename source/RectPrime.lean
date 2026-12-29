-- Genuine prime fourth coordinates and a Liouville gap on arbitrary admissible Cartesian products.
-- Partial result. Compile ParityCore (and AbundantTwo) first.
import ParityCore

-- RectSkew
namespace Barycenter.Rect
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2900000
variable {i j t a z w v b u R D E n m y q N : ℕ} {M Y S : Finset ℕ}
variable {f g A B : ℕ → ℂ} {H L : ℝ}

def skew (M Y : Finset ℕ) (q : ℕ) (A B f : ℕ → ℂ) :=
  ∑ m∈M,∑ y∈Y,A m*B y*f (m+q-y)

lemma one_delta (hm : m+q ∈ Icc 1 N)
    (hy : ∀ s∈S,y+s ∈ Icc 1 N) (hh : m+q-y ∈ S) (h : y ≤ m+q) (f : ℕ → ℂ) :
    ∑ a∈Icc 1 N, e ((a:ℝ)/N*y)*expSum f S ((a:ℝ)/N)*conj (e ((a:ℝ)/N*(m+q:ℕ))) =
      (N:ℂ)*f (m+q-y) := by
  unfold expSum
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  have he (s : ℕ) (hs : s ∈ S) :
      (∑ a∈Icc 1 N,e ((a:ℝ)/N*y)*(f s*e ((a:ℝ)/N*s))*conj (e ((a:ℝ)/N*(m+q:ℕ)))) =
        if m+q-y=s then (N:ℂ)*f s else 0 := by
    have ht := freq_delta (hy s hs) hm
    simp only [show y+s=m+q ↔ m+q-y=s by omega] at ht
    rw [show (if m+q-y=s then (N:ℂ)*f s else 0) =
      (if m+q-y=s then (N:ℂ) else 0)*f s by split <;> simp,← ht,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [Nat.cast_add y,mul_add,e_add];ring
  rw [sum_congr rfl he]
  simp [hh]

lemma skew_eq (hm : ∀ m∈M,m+q ∈ Icc 1 N)
    (hy : ∀ y∈Y, ∀ s∈S,y+s ∈ Icc 1 N)
    (hh : ∀ m∈M, ∀ y∈Y, m+q-y ∈ S ∧ y ≤ m+q) (A B f : ℕ → ℂ) :
    (N:ℂ)*skew M Y q A B f =
      ∑ a∈Icc 1 N,conj (expSum (fun m => conj (A m)) M ((a:ℝ)/N)) *
        expSum B Y ((a:ℝ)/N) * expSum f S ((a:ℝ)/N) * conj (e ((a:ℝ)/N*q)) := by
  let W (a : ℕ) := expSum f S ((a:ℝ)/N)
  change _ = ∑ a∈Icc 1 N,conj (expSum (fun m => conj (A m)) M ((a:ℝ)/N)) *
        expSum B Y ((a:ℝ)/N) * W a * conj (e ((a:ℝ)/N*q))
  unfold skew expSum
  simp only [map_sum,map_mul,starRingEnd_self_apply,sum_mul]
  simp only [mul_sum,sum_mul]
  rw [sum_comm (s:=Icc 1 N)]
  refine sum_congr rfl fun m h₁ => ?_
  rw [sum_comm (s:=Icc 1 N)]
  refine sum_congr rfl fun y h₂ => ?_
  have h₃ := hh m h₁ y h₂
  have he := one_delta (hm m h₁) (hy y h₂) h₃.1 h₃.2 f
  rw [show (N:ℂ)*(A m*B y*f (m+q-y)) = A m*B y*((N:ℂ)*f (m+q-y)) by ring,
    ← he,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold W
  rw [Nat.cast_add m,mul_add,e_add,map_mul];ring

lemma skew_bound (hn : 0 < N) (hM : M ⊆ Icc 1 N) (hY : Y ⊆ Icc 1 N)
    (hm : ∀ m∈M,m+q ∈ Icc 1 N)
    (hy : ∀ y∈Y, ∀ s∈S,y+s ∈ Icc 1 N)
    (hh : ∀ m∈M, ∀ y∈Y, m+q-y ∈ S ∧ y ≤ m+q)
    (ha : small M A L) (hb : small Y B L) (hH : 0 ≤ H)
    (hf : ∀ α : ℝ, ‖expSum f S α‖ ≤ H) :
    ‖skew M Y q A B f‖ ≤ (N:ℝ)*L^2*H := by
  have ha' : small M (fun m => conj (A m)) L := fun i hi => by simpa using ha i hi
  have he := mean_hat hM ha' 0
  have ht := mean_hat hY hb 0
  simp only [add_zero] at he ht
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
end
end Barycenter.Rect

-- RectSlices
namespace Barycenter.Rect
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2900000
variable {i j t a z w v b u R D E n m y q N : ℕ} {M Y S : Finset ℕ}
variable {f g A B : ℕ → ℂ} {H L : ℝ}

def fourW (z : ℕ) (m y q : ℕ) (f : ℕ → ℂ) :=
  pwgt z q * pwgt z (m-q) * pwgt z (y-q) * f (m+q-y)

lemma end_info (h : Triple.box t u m y) (hq : q∈Triple.segment t u) :
    m+q-y ∈ whole t ∧ y ≤ m+q := by
  obtain ⟨_,_,hy,_,_,_,hr,_⟩ := inside h hq
  have hh := h.2.2.1
  exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩

lemma one_slice (h : Board t u (M ×ˢ Y)) (ht : 16 ≤ t)
    (hx : M.Nonempty) (hy : Y.Nonempty)
    (hq : q∈Triple.segment t u) (hf : ∀ α : ℝ, ‖expSum f (whole t) α‖ ≤ H)
    (hH : 0 ≤ H) (z : ℕ) :
    ‖∑ x∈M ×ˢ Y, fourW z x.1 x.2 q f‖ ≤ (4*log t)*(100*t*(4*log t)^2*H) := by
  have hb (m : ℕ) (hm : m∈M) (y : ℕ) (hh : y∈Y) : Triple.box t u m y :=
    (h (m,y) (mem_product.mpr ⟨hm,hh⟩)).1
  obtain ⟨m₀,hm₀⟩ := hx
  obtain ⟨y₀,hy₀⟩ := hy
  have hM : M ⊆ Icc 1 (100*t) := fun m hm =>
    (mem_product.mp (h.in_grid (show (m,y₀)∈M ×ˢ Y from mem_product.mpr ⟨hm,hy₀⟩))).1
  have hY : Y ⊆ Icc 1 (100*t) := fun y hh =>
    (mem_product.mp (h.in_grid (show (m₀,y)∈M ×ˢ Y from mem_product.mpr ⟨hm₀,hh⟩))).2
  let A := fun m => pwgt z (m-q)
  let B := fun y => pwgt z (y-q)
  have hs := skew_bound (q:=q) (by omega) hM hY (S:=whole t)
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
    (fun m hm => psmall ht z _ (inside (hb m hm y₀ hy₀) hq).2.2.2.2.1)
    (fun y hh => psmall ht z _ (inside (hb m₀ hm₀ y hh) hq).2.2.2.2.2.1) hH hf
  have hi := psmall ht z _ (inside (hb m₀ hm₀ y₀ hy₀) hq).1
  rw [sum_product,show (∑ m∈M,∑ y∈Y, fourW z m y q f) = pwgt z q * skew M Y q A B f by
    simp only [fourW,skew,A,B,mul_sum,mul_assoc],norm_mul]
  push_cast at hs
  exact mul_le_mul hi hs (norm_nonneg _) ((norm_nonneg _).trans hi)

def hitPrice (t a : ℕ) := (t:ℝ)*(4*log t*(100*t*(4*log t)^2*scaleD t a))

lemma all_slices (h : Board t u (M ×ˢ Y)) (hx : M.Nonempty) (hy : Y.Nonempty)
    (hr : ready t a v) (z : ℕ) :
    ‖∑ x∈M ×ˢ Y,∑ q∈Triple.segment t u, fourW z x.1 x.2 q (rwgt v.primesLE - pwgt v)‖ ≤
      hitPrice t a := by
  have ht := hr.1
  have hl : 0 < log t := by linarith only [hr.2.1]
  have hf (α : ℝ) : ‖expSum (rwgt v.primesLE - pwgt v) (whole t) α‖ ≤ scaleD t a := by
    unfold expSum
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib]
    exact hr.2.2.2.2 (32*t) (by omega) le_rfl α
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun q hq =>
    one_slice h ht hx hy hq hf (by unfold scaleD;positivity) z).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,show (Triple.segment t u).card=t by simp [Triple.segment]]
  rfl
end
end Barycenter.Rect

-- RectLevels
namespace Barycenter.Rect
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 6000
variable {i j t a z w v b u R D E n m y q N : ℕ} {M Y S : Finset ℕ}
variable {f g : ℕ → ℂ} {H L : ℝ}

lemma second_level (a : ℕ) : ∀ᶠ t : ℕ in atTop, ∃ z k : ℕ, Level t z k (B a) ∧ ready t (B a) z := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (primes_fourier (B a))
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 16,level_exists (B a)] with t ht ht' h
  let A := B a
  obtain ⟨z,k,hk⟩ := h
  have hw := hk t le_rfl (by omega)
  have hz := hw.1
  have hl := hw.2.1
  have hp : 0 < log t := by linarith
  refine ⟨z,k,hw,ht',hl,hz,(Nat.pow_le_pow_right (by omega) (by omega : 88 ≤ k+200)).trans
    hw.2.2.2.2.2,?_⟩
  change ∀ N : ℕ, t ≤ N → N ≤ 32*t → close (Icc 1 N) (rwgt z.primesLE) (pwgt z) (scaleD t A)
  intro N hn hn' α
  have hlog := log_le_log (by positivity : (0:ℝ)<t) (by exact_mod_cast hn : (t:ℝ)≤N)
  refine (h₀ N (ht.trans hn) z k (hk N hn (by omega)) α).trans ?_
  have he : (N:ℝ) ≤ 32*t := by exact_mod_cast hn'
  calc
    _ ≤ 32000*((32*(t:ℝ))/(log t)^A) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (pow_le_pow_left₀ hp.le hlog A)).trans
        (div_le_div_of_nonneg_right he (by positivity))
    _ = scaleD t A := by unfold scaleD; ring
structure Levels (t a z v : ℕ) : Prop where
  big : Large t
  hz : ready t (K a) z
  hv : ready t (B a) v
  hi : v ≤ z
  hc : v^130*z^89 ≤ t
  ub : ((v^130:ℕ):ℝ) ≤ (log t)^(J a)
  he : v^130 ≤ t

lemma both_levels (a : ℕ) : ∀ᶠ t : ℕ in atTop, ∃ z v, Levels t a z v := by
  filter_upwards [first_level a,second_level a,large_eventually] with t ht ht' hl
  obtain ⟨z,j,hz,h₁⟩ := ht
  obtain ⟨v,k,hv,h₂⟩ := ht'
  have hlog : 1 ≤ log t := by linarith only [hl.h₁]
  have hb : ((v^130:ℕ):ℝ) ≤ (log t)^(J a) := by
    rw [J,pow_mul,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hv.2.2.2.1 _
  have he : v^130 ≤ z := by
    have hh : J a ≤ 2*(K a+6) := by unfold K;omega
    exact_mod_cast hb.trans ((pow_le_pow_right₀ hlog hh).trans hz.2.2.1)
  have hzz := hz.1
  refine ⟨z,v,hl,h₁,h₂,(Nat.le_self_pow (by decide : (130:ℕ) ≠ 0) _).trans he,
    ?_,hb,(Nat.pow_le_pow_right (by have := hv.1;omega) (by omega : 130 ≤ k+200)).trans hv.2.2.2.2.2⟩
  refine (Nat.mul_le_mul_right _ he).trans ?_
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right (by omega) (by omega : 89+1 ≤ j+200)).trans hz.2.2.2.2.2

lemma budget_low (h : Levels t a z v) (hl : Large t) :
    ((v^130:ℕ):ℝ)^2*unitPrice t (K a) ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith [hl.h₁]
  have hp : 0 < log t := by linarith
  have hc : 96*1024000*(100:ℝ)^2 ≤ log t := by linarith [hl.h₁]
  have hd := pow_le_pow_right₀ hv (by unfold K;omega : a+12+1+(J a*2+2) ≤ K a)
  refine le_trans ?_ (squeeze hc (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.ub 2)
    (by unfold unitPrice scaleD; positivity : 0 ≤ unitPrice t (K a))).trans_eq ?_
  unfold unitPrice scaleD
  rw [Nat.cast_mul,Nat.cast_ofNat,pow_add (log t) (J a*2) 2,pow_mul]
  ring

lemma budget_high (hl : Large t) :
    hitPrice t (B a) ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith only [hl.h₁]
  have hc : (6400:ℝ)*1024000 ≤ log t := by linarith only [hl.h₁]
  have hd := pow_le_pow_right₀ hv (by unfold B;omega : a+12+1+3 ≤ B a)
  refine le_trans (le_of_eq ?_) (squeeze hc (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  unfold hitPrice scaleD
  ring

lemma lower (h : Levels t a z v) (hb : Board t u (M ×ˢ Y)) (hu : t ≤ u) (hu' : u ≤ 12*t) :
    ((M ×ˢ Y).card:ℝ)*lossMain t z ≤
    (∑ x∈M ×ˢ Y,(trueMass u t x.1 x.2 z).val v.primesLE ∅) + toler t a := by
  have h₀ := sum_le_sum (s:=M ×ˢ Y) fun x hx =>
    true_lower (hb x hx).1 (hb x hx).2 h.hz.2.2.1 h.hc (Nat.primesLE_mono h.hi)
      (by have := h.hv.2.2.1;omega : 2 ≤ v) (Subset.refl _) le_rfl
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at h₀
  exact h₀.trans (add_le_add_right ((total_budget h.hz hu hu' h.he _ hb.in_grid).trans (budget_low h h.big)) _)
end
end Barycenter.Rect

-- RectHits
namespace Barycenter.Rect
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2900000
variable {i j t a z w v b u R D E n m y q N : ℕ} {M Y S : Finset ℕ}
variable {f g A B : ℕ → ℂ} {H L : ℝ}

def seats (t u m y : ℕ) := (Triple.segment t u).filter fun q =>
  Pair m q ∧ Pair m (y-q) ∧ q ≠ y-q
def hits (t u m y : ℕ) := ((seats t u m y).card:ℝ)
lemma seats_ok (h : Triple.box t u m y) (hq : q∈seats t u m y) :
    Pair m q ∧ Pair m (y-q) ∧ q ≠ y-q ∧ Mid m q ∧ q+(y-q)=y := by
  obtain ⟨hi,h₁,h₂,h₃⟩ := mem_filter.mp hq
  obtain ⟨_,_,hy,hc,_⟩ := inside h hi
  exact ⟨h₁,h₂,h₃,hc,by omega⟩

lemma rough_eq (h : Triple.box t u m y) (v z : ℕ) :
    ((trueMass u t m y z).val v.primesLE ∅:ℂ) =
      ∑ q∈Triple.segment t u,fourW z m y q (rwgt v.primesLE) := by
  simp only [trueMass,measured,empty_union,Complex.ofReal_sum,Complex.ofReal_mul,trueW_cast]
  refine sum_congr rfl fun q hq => ?_
  have he : validHit y (m+q) v.primesLE ∅ ↔ avoid v.primesLE (m+q-y) := by
    have hx := (end_info h hq).2
    simp only [validHit,avoid,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
    exact forall_congr' fun l => forall_congr' fun _ =>
      not_congr (Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' hx))
  unfold fourW rwgt test
  simp only [he]
  split <;> simp

lemma hits_bound (h : Triple.box t u m y) (v z : ℕ) :
    ‖∑ q∈Triple.segment t u,fourW z m y q (pwgt v)‖ ≤
      (hits t u m y+1)*(4*log t)^4 := by
  have ht := h.1
  let P := insert (y/2) (seats t u m y)
  have he (q : ℕ) (hq : q ∈ Triple.segment t u) :
      ‖fourW z m y q (pwgt v)‖ ≤ if q∈P then (4*log t)^4 else 0 := by
    obtain ⟨h₁,h₂,h₃,_,h₅,h₆,h₇,_⟩ := inside h hq
    by_cases hh : fourW z m y q (pwgt v) = 0
    · rw [hh,norm_zero];split <;> positivity
    unfold fourW at hh
    simp only [mul_eq_zero,not_or] at hh
    obtain ⟨⟨⟨hq',ha⟩,hr⟩,hs⟩ := hh
    have hq₀ : q∈P := by
      by_cases hx : q=y-q
      · exact mem_insert.mpr (Or.inl (by omega))
      rw [show m+q-y=m-(y-q) by omega] at hs
      exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hq,
        ⟨h₂,prime_of_weight hq',prime_of_weight ha⟩,
        ⟨h₇,prime_of_weight hr,prime_of_weight hs⟩,hx⟩))
    rw [ite_eq_left hq₀,fourW]
    simp only [norm_mul]
    have hm := psmall ht z
    have hn := psmall ht v
    rw [show (4*log t)^4 = 4*log t*(4*log t)*(4*log t)*(4*log t) by ring]
    have hl := log_nonneg (by exact_mod_cast (show 1 ≤ t by omega) : (1:ℝ) ≤ t)
    gcongr
    · exact hm q h₁
    · exact hm _ h₅
    · exact hm _ h₆
    · exact hn _ (end_info h hq).1
  refine (norm_sum_le _ _).trans ((sum_le_sum he).trans ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold hits
  exact_mod_cast (card_le_card (show ((Triple.segment t u).filter (· ∈ P)) ⊆ P from
    fun _ hh => (mem_filter.mp hh).2)).trans (card_insert_le ..)
end
end Barycenter.Rect

-- RectCompare
namespace Barycenter.Rect
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2900000
variable {i j t a z w v b u R D E n m y q N : ℕ} {M Y S : Finset ℕ}
variable {f g A B : ℕ → ℂ} {H L : ℝ}

def total (t u : ℕ) (M Y : Finset ℕ) := ∑ x∈M ×ˢ Y, hits t u x.1 x.2

lemma upper (h : Levels t a z v) (hb : Board t u (M ×ˢ Y))
    (hx : M.Nonempty) (hy : Y.Nonempty) :
    ∑ x∈M ×ˢ Y,(trueMass u t x.1 x.2 z).val v.primesLE ∅ ≤
      toler t a+(total t u M Y + ((M ×ˢ Y).card:ℝ))*(4*log t)^4 := by
  let Q (f : ℕ → ℂ) := ∑ x∈M ×ˢ Y,∑ q∈Triple.segment t u, fourW z x.1 x.2 q f
  have hh : ((∑ x∈M ×ˢ Y,(trueMass u t x.1 x.2 z).val v.primesLE ∅ : ℝ):ℂ) =
      Q (rwgt v.primesLE - pwgt v) + Q (pwgt v) := by
    unfold Q
    rw [Complex.ofReal_sum,← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [rough_eq (hb x hx).1,← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp only [fourW,Pi.sub_apply,mul_sub,sub_add_cancel]
  have hs := norm_add_le (Q (rwgt v.primesLE - pwgt v)) (Q (pwgt v))
  rw [← hh,Complex.norm_real,Real.norm_eq_abs] at hs
  refine (le_abs_self _).trans (hs.trans (add_le_add
    ((all_slices hb hx hy h.hv z).trans (budget_high h.big)) ?_))
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x hx => hits_bound (hb x hx).1 v z).trans_eq ?_)
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma economy {V T L P : ℝ} (hl : 10^14 ≤ L) (ht : L^12 ≤ T)
    (hv : 0 ≤ V) (_hp : 0 ≤ P)
    (he : V*(T/(9600*L^4)) ≤ V*T/L^12 + (P+V)*(4*L)^4 + V*T/L^12) :
    V*T ≤ 3000000*L^8*P := by
  have hl₁ : 1 ≤ L := by linarith
  have hl₂ : 0 < L := by linarith
  have ht₀ : 0 ≤ T := (by positivity : 0 ≤ L^12).trans ht
  have h₀ := pow_le_pow_right₀ hl₁ (by decide : (9:ℕ) ≤ 12)
  have h₁ : 10^14*L^8 ≤ T := (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ L^8)).trans
    (by rw [← pow_succ'];exact h₀.trans ht)
  have h₂ : 10^14*(V*T/L^12)*(9600*L^4) ≤ 9600*V*T := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hx : 10^14*L^4 ≤ L^12 := by
      refine (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ L^4)).trans ?_
      rw [← pow_succ'];exact pow_le_pow_right₀ hl₁ (by decide)
    linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ V*T)]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  linarith only [he,h₂,mul_le_mul_of_nonneg_right h₁ hv,show 0 ≤ V*T by positivity,
    show 0 ≤ L^8*P by positivity]
end
end Barycenter.Rect

-- RectSharp
namespace Barycenter.Rect
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2900000
variable {i j t a z w v b u R D E n m y q N : ℕ} {M Y S : Finset ℕ}
variable {f g : ℕ → ℂ} {H L : ℝ}

open AbundantTwo

structure Sharp (t a z v : ℕ) : Prop extends Levels t a z v where
  sz : scale z ≤ 1
  sv : scale v ≤ 1
  hlog : log z ≤ 600*log v

lemma sharp_levels (a : ℕ) : ∀ᶠ t : ℕ in atTop, ∃ z v, Sharp t a z v := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp scale_bounds
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [first_level a,second_level a,large_eventually,hg.eventually_ge_atTop (N:ℝ)]
    with t ht ht' hl h₀
  change (N:ℝ) ≤ log t at h₀
  obtain ⟨z,j,hz,h₁⟩ := ht
  obtain ⟨v,k,hv,h₂⟩ := ht'
  have hlog : 1 ≤ log t := by linarith only [hl.h₁]
  have hb : ((v^130:ℕ):ℝ) ≤ (log t)^(J a) := by
    rw [J,pow_mul,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hv.2.2.2.1 _
  have he : v^130 ≤ z := by
    have hh : J a ≤ 2*(K a+6) := by unfold K;omega
    exact_mod_cast hb.trans ((pow_le_pow_right₀ hlog hh).trans hz.2.2.1)
  have hzz := hz.1

  have hv₀ := hv.1
  have hlog₀ : log z ≤ 600*log v := by
    have hex : 2*(K a+6)+2 ≤ 2*(B a+6)*600 := by unfold K J B;omega
    have heq := pow_le_pow_right₀ hlog hex
    rw [pow_mul] at heq
    have hvz := hz.2.2.2.1.trans (heq.trans (pow_le_pow_left₀ (by positivity) hv.2.2.1 600))
    have hh := log_le_log (by positivity) hvz
    rwa [Real.log_pow,show ((600:ℕ):ℝ)=600 by norm_num] at hh
  have hv₁ : N ≤ v := by
    have heq := pow_le_pow_right₀ hlog (by omega : 1 ≤ 2*(B a+6))
    rw [pow_one] at heq
    exact_mod_cast h₀.trans (heq.trans hv.2.2.1)
  have hv₂ : v ≤ z := (Nat.le_self_pow (by decide : (130:ℕ) ≠ 0) _).trans he
  refine ⟨z,v,⟨⟨hl,h₁,h₂,hv₂,?_,hb,
    (Nat.pow_le_pow_right (by omega) (by omega : 130 ≤ k+200)).trans hv.2.2.2.2.2⟩,
    (hN z (hv₁.trans hv₂)).2.2,(hN v hv₁).2.2,hlog₀⟩⟩
  refine (Nat.mul_le_mul_right _ he).trans ?_
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right (by omega) (by omega : 89+1 ≤ j+200)).trans hz.2.2.2.2.2

lemma weighted {c : ℝ} (ht : 16 ≤ t) (_hz : 16 ≤ z) (hL : log z ≤ c*log v)
    (hc : 0 ≤ c) (hv : scale v ≤ 1) (hi : i∈whole t) :
    ‖pwgt v i‖*log z ≤ c*(4*log t) := by
  have hn := log_natCast_nonneg t
  have hh := (sharp_weight ht v i hi)
  have h₁ := mul_le_mul hh hL (log_natCast_nonneg _) ((norm_nonneg _).trans hh)
  unfold scale at hv
  linarith only [h₁,mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ c*log t)]

lemma scaled_hit (h : Sharp t a z v) (hb : Triple.box t u m y) (hi : i∈Triple.segment t u) :
    ‖fourW z m y i (pwgt v)‖*(log z)^4 ≤ 600*(4*log t)^4 := by
  obtain ⟨h₁,_,_,_,h₂,h₃,_⟩ := inside hb hi
  have ht := h.hz.1
  have hz := h.hz.2.2.1
  have hm {j : ℕ} (hj : j∈whole t) : ‖pwgt z j‖*log z ≤ 4*log t := by
    simpa only [one_mul] using weighted ht hz (v:=z) (c:=1) (by simp) zero_le_one h.sz hj
  have hv := weighted ht hz h.hlog (by norm_num) h.sv (end_info hb hi).1
  have hx := log_natCast_nonneg z
  have hh := log_natCast_nonneg t
  unfold fourW
  simp only [norm_mul]
  have hp := mul_le_mul (mul_le_mul (mul_le_mul (hm h₁) (hm h₂) (by positivity)
    (by positivity)) (hm h₃) (by positivity) (by positivity)) hv (by positivity) (by positivity)
  linarith only [hp]
end
end Barycenter.Rect

-- RectCost
namespace Barycenter.Rect
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2900000
variable {i j t a z w v b u R D E n m y q N : ℕ} {M Y S : Finset ℕ}
variable {f g : ℕ → ℂ} {H L : ℝ}

lemma hits_sharp (h : Triple.box t u m y) (hsharp : Sharp t a z v) :
    ‖∑ q∈Triple.segment t u,fourW z m y q (pwgt v)‖ ≤
      (hits t u m y+1)*(600*(4*log t)^4/(log z)^4) := by
  have hz := hsharp.hz.2.2.1
  have hl : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  let P := insert (y/2) (seats t u m y)
  have he (q : ℕ) (hq : q ∈ Triple.segment t u) :
      ‖fourW z m y q (pwgt v)‖ ≤ if q∈P then 600*(4*log t)^4/(log z)^4 else 0 := by
    obtain ⟨_,h₂,h₃,_,_,_,h₇,_⟩ := inside h hq
    by_cases hh : fourW z m y q (pwgt v) = 0
    · rw [hh,norm_zero];split <;> positivity
    unfold fourW at hh
    simp only [mul_eq_zero,not_or] at hh
    obtain ⟨⟨⟨hq',ha⟩,hr⟩,hs⟩ := hh
    have hq₀ : q∈P := by
      by_cases hx : q=y-q
      · exact mem_insert.mpr (Or.inl (by omega))
      rw [show m+q-y=m-(y-q) by omega] at hs
      exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hq,
        ⟨h₂,prime_of_weight hq',prime_of_weight ha⟩,
        ⟨h₇,prime_of_weight hr,prime_of_weight hs⟩,hx⟩))
    rw [ite_eq_left hq₀,le_div_iff₀ (by positivity)]
    exact scaled_hit hsharp h hq
  refine (norm_sum_le _ _).trans ((sum_le_sum he).trans ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold hits
  exact_mod_cast (card_le_card (show ((Triple.segment t u).filter (· ∈ P)) ⊆ P from
    fun _ hh => (mem_filter.mp hh).2)).trans (card_insert_le ..)

lemma upper_sharp (h : Sharp t a z v) (hb : Board t u (M ×ˢ Y))
    (hx : M.Nonempty) (hy : Y.Nonempty) :
    ∑ x∈M ×ˢ Y,(trueMass u t x.1 x.2 z).val v.primesLE ∅ ≤
      toler t a+(total t u M Y + ((M ×ˢ Y).card:ℝ))*(600*(4*log t)^4/(log z)^4) := by
  let Q (f : ℕ → ℂ) := ∑ x∈M ×ˢ Y,∑ q∈Triple.segment t u, fourW z x.1 x.2 q f
  have hh : ((∑ x∈M ×ˢ Y,(trueMass u t x.1 x.2 z).val v.primesLE ∅ : ℝ):ℂ) =
      Q (rwgt v.primesLE - pwgt v) + Q (pwgt v) := by
    unfold Q
    rw [Complex.ofReal_sum,← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [rough_eq (hb x hx).1,← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp only [fourW,Pi.sub_apply,mul_sub,sub_add_cancel]
  have hs := norm_add_le (Q (rwgt v.primesLE - pwgt v)) (Q (pwgt v))
  rw [← hh,Complex.norm_real,Real.norm_eq_abs] at hs
  refine (le_abs_self _).trans (hs.trans (add_le_add
    ((all_slices hb hx hy h.hv z).trans (budget_high h.big)) ?_))
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x hx => hits_sharp (hb x hx).1 h).trans_eq ?_)
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  rfl



lemma sharp_economy {V T L P W : ℝ} (hl : 10^14 ≤ L) (ht : L^12 ≤ T)
    (hw : 0 < W) (hw' : W ≤ L) (hv : 0 ≤ V)
    (he : V*(T/(9600*W^4)) ≤ V*T/L^12 + (P+V)*(600*(4*L)^4/W^4) + V*T/L^12) :
    V*T ≤ 2000000000*L^4*P := by
  have hl₁ : 1 ≤ L := by linarith
  have hl₂ : 0 < L := by linarith
  have ht₀ : 0 ≤ T := (by positivity : 0 ≤ L^12).trans ht
  have h₁ : 10^14*L^4 ≤ T := (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ L^4)).trans
    (by rw [← pow_succ'];exact (pow_le_pow_right₀ hl₁ (by decide : (4:ℕ)+1 ≤ 12)).trans ht)
  have h₂ : 10^14*(V*T/L^12)*(9600*W^4) ≤ 9600*V*T := by
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hx : 10^14*W^4 ≤ L^12 := by
      refine (mul_le_mul hl (pow_le_pow_left₀ hw.le hw' 4) (by positivity) hl₂.le).trans ?_
      rw [← pow_succ'];exact pow_le_pow_right₀ hl₁ (by decide)
    linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ V*T)]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),add_mul,add_mul (V*T/L^12),
    mul_assoc (P+V)] at he
  have h₃ : 600*(4*L)^4/W^4*(9600*W^4) = 600*(4*L)^4*9600 := by field_simp
  rw [h₃] at he
  linarith only [he,h₂,mul_le_mul_of_nonneg_right h₁ hv,show 0 ≤ V*T by positivity]

end
end Barycenter.Rect

-- RectStrong
namespace Barycenter.Rect
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2900000
variable {i j t a z w v b u R D E n m y q N : ℕ} {M Y S : Finset ℕ}
variable {f g : ℕ → ℂ} {H L : ℝ}

theorem rectangles4 (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
    ∀ M Y : Finset ℕ, Board t u (M ×ˢ Y) →
      (t:ℝ)^2 ≤ ((M ×ˢ Y).card:ℝ)*(log t)^a →
      ((M ×ˢ Y).card:ℝ)*t ≤ 2000000000*(log t)^4*total t u M Y := by
  filter_upwards [sharp_levels a] with t h u hu hu' M Y hb hf
  obtain ⟨z,v,h⟩ := h
  have ht := h.hz.1
  have hl : 0 < log t := by linarith only [h.big.h₁]
  have hn : 0 < ((M ×ˢ Y).card:ℝ) :=
    pos_of_mul_pos_left ((by positivity : 0 < (t:ℝ)^2).trans_le hf) (by positivity)
  obtain ⟨x,hxx⟩ := card_pos.mp (by exact_mod_cast hn : 0 < (M ×ˢ Y).card)
  have hx : M.Nonempty := ⟨x.1,(mem_product.mp hxx).1⟩
  have hy : Y.Nonempty := ⟨x.2,(mem_product.mp hxx).2⟩
  have hz := h.hz.2.2.1
  have hz₀ : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hz' : z ≤ t := (Nat.le_self_pow (by decide : (88:ℕ) ≠ 0) _).trans h.hz.2.2.2.1
  have hz₁ := log_le_log (by positivity : 0 < (z:ℝ)) (by exact_mod_cast hz' : (z:ℝ) ≤ t)
  have hh : toler t a ≤ ((M ×ˢ Y).card:ℝ)*t/(log t)^12 := by
    unfold toler
    rw [pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (t:ℝ)*(log t)^12)]
  refine sharp_economy h.big.h₁ h.big.h₄ hz₀ hz₁ hn.le ?_
  exact (lower h.toLevels hb hu hu').trans
    (add_le_add ((upper_sharp h hb hx hy).trans (add_le_add_left hh _)) hh)

theorem some_cell4 (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
    ∀ M Y : Finset ℕ, Board t u (M ×ˢ Y) →
      (t:ℝ)^2 ≤ ((M ×ˢ Y).card:ℝ)*(log t)^a →
      ∃ m∈M, ∃ y∈Y, (t:ℝ) ≤ 2000000000*(log t)^4 * hits t u m y := by
  filter_upwards [rectangles4 a,eventually_ge_atTop 1] with t h ht u hu hu' M Y hb hf
  have hh := h u hu hu' M Y hb hf
  have hn : 0 < ((M ×ˢ Y).card:ℝ) :=
    pos_of_mul_pos_left ((by positivity : 0 < (t:ℝ)^2).trans_le hf)
      (by have := log_nonneg (by exact_mod_cast ht : (1:ℝ) ≤ t);positivity)
  by_contra! he
  unfold total at hh
  rw [mul_sum,← nsmul_eq_mul,← sum_const] at hh
  apply hh.not_gt
  exact sum_lt_sum_of_nonempty (card_pos.mp (by exact_mod_cast hn)) fun x hx =>
    he _ (mem_product.mp hx).1 _ (mem_product.mp hx).2
end
end Barycenter.Rect

-- RectSigned
namespace Barycenter.Rect
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open AnalyticNumberTheory.AdditiveNumberTheory
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2900000
variable {i j t a z w v b u R D E n m y q N : ℕ} {M Y S : Finset ℕ}
variable {f g : ℕ → ℂ} {H L : ℝ}

lemma true_in (h : Triple.box t u m y) : seats t u m y ⊆ Parity.trueSet t m y := by
  intro q hq
  obtain ⟨hp,hr,hne,hm,hy⟩ := seats_ok h hq
  have h₀ := mem_Ioc.mp (mem_filter.mp hq).1
  have hh := h
  unfold Triple.box at hh
  have hx : t < (m-(y-q))^12 := by
    have ht : t ≤ 2*(m-(y-q)) := by omega
    have hs : 3 ≤ m-(y-q) := by omega
    refine lt_of_lt_of_le (b:=(m-(y-q))^2) ?_ (Nat.pow_le_pow_right (by omega) (by decide))
    nlinarith only [ht,hs]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hp.1,y-q,hp,hr.1,hr.2.1,hne,hm,hy,
    Parity.strict_prime hr.2.2 hx⟩,hr.2.2⟩

def plain (t : ℕ) (M Y : Finset ℕ) :=
    ∑ x∈M ×ˢ Y,Parity.T t x.1 x.2
def signed (t : ℕ) (M Y : Finset ℕ) :=
    ∑ x∈M ×ˢ Y,Parity.S t x.1 x.2

lemma track (h : Board t u (M ×ˢ Y)) :
    2*total t u M Y ≤ plain t M Y - signed t M Y := by
  unfold plain signed total
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [← Parity.identity]
  unfold hits
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (true_in (h x hx).1))) (by norm_num)

theorem parity_saving (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
    ∀ M Y : Finset ℕ, Board t u (M ×ˢ Y) →
      (t:ℝ)^2 ≤ ((M ×ˢ Y).card:ℝ)*(log t)^a →
      signed t M Y + ((M ×ˢ Y).card:ℝ)*t/(1000000000*(log t)^4) ≤ plain t M Y := by
  filter_upwards [rectangles4 a,eventually_ge_atTop 16] with t ht hb u hu hu' M Y h hc
  have hh := ht u hu hu' M Y h hc
  have hl := log_pos (by exact_mod_cast (by omega : 1 < t) : (1:ℝ) < t)
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith only [hh,mul_le_mul_of_nonneg_right (track h) (by positivity : 0 ≤ (log t)^4)]
end
end Barycenter.Rect
#print axioms Barycenter.Rect.skew_bound
#print axioms Barycenter.Rect.all_slices
#print axioms Barycenter.Rect.seats_ok
#print axioms Barycenter.Rect.rough_eq
#print axioms Barycenter.Rect.lower
#print axioms Barycenter.Rect.upper_sharp
#print axioms Barycenter.Rect.rectangles4
#print axioms Barycenter.Rect.some_cell4
#print axioms Barycenter.Rect.true_in
#print axioms Barycenter.Rect.parity_saving
