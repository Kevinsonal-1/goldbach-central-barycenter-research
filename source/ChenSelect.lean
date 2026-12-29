-- Selection of levels and transfer to arithmetic shifts under Signal and Input3.
-- Partial result. Compile ChenBoard2 first.
import ChenBoard2

-- ChenChoose
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}

open Eight
variable {n : ℕ}
lemma choose_base (W : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ n : ℕ, W ≤ n ∧ 6000 ≤ n ∧ n^2998 ≤ t ∧ t < (n+1)^2998 := by
  let V := max W 6000
  filter_upwards [eventually_ge_atTop (V^2998)] with t ht
  rcases select_level t 2998 (by decide) with h|⟨n,_,hn,hn'⟩
  · exact False.elim (h.not_ge ((Nat.pow_le_pow_left
      (by unfold V;omega : 8 ≤ V) 2998).trans ht))
  have hv : V ≤ n := by
    by_contra! hh
    exact hn'.not_ge ((Nat.pow_le_pow_left hh 2998).trans ht)
  exact ⟨n,(le_max_left _ _).trans hv,(le_max_right _ _).trans hv,hn,hn'⟩

lemma base_fits (hn : 6000 ≤ n) (hs : n^2998 ≤ t) (hb : b ≤ n)
    (hd : D ≤ b) : fits t D b := by
  have hp : 0 < n := by omega
  calc
    400*(2*D*b^101)^3 ≤ n*(n*n*n^101)^3 := by gcongr <;> omega
    _ = n^(1+(1+1+101)*3) := by simp only [pow_add,pow_one,pow_mul]
    _ ≤ t := (Nat.pow_le_pow_right hp (by decide : 1+(1+1+101)*3 ≤ 2998)).trans hs

def Signal : Prop := ∃ N : ℕ, ∀ n v t : ℕ, N ≤ v → v ≤ n →
  n^2998 ≤ t → 20*t < n^3000 → Gap t (n^270) (n^1000) v (n^1497) (n^1000)

lemma select_sizes (hI : Five.Input3) (a N : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ n v b j : ℕ,
    Sizes t a (n^270) (n^1000) v b (n^1498) (v^142) (n^1497) j (n^1000) ∧
    Five.Range3 (n^1498) ∧ N ≤ v ∧ v ≤ n ∧ n^2998 ≤ t ∧ 20*t < n^3000 := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨W,hW⟩ := eventually_atTop.mp ((level_exists (B a)).and ((hg.eventually_ge_atTop 6000).and
    ((Twin.slow (2*(2*(Ac a+1+6)+2))).and (eventually_ge_atTop (2^2998)))))
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp hI
  filter_upwards [get_wide (Ac a),choose_base (max W R₀),hg.eventually_ge_atTop (N:ℝ),
    large_eventually,eventually_ge_atTop (400^4)] with t h₁ h₂ h₃ h₄ h₅
  change (N:ℝ) ≤ log t at h₃
  obtain ⟨b,l,hwide,hb⟩ := h₁
  obtain ⟨n,hn,hn',hs,ht⟩ := h₂
  obtain ⟨⟨v,j,hv⟩,hl,hslow,hbig⟩ := hW n ((le_max_left _ _).trans hn)
  have h := hv n le_rfl (by omega)
  change 6000 ≤ log n at hl
  have hl' := hb.2.1
  have hlog : 1 ≤ log t := by linarith only [hl']
  have hp : 1 ≤ log n := by linarith only [hl]
  have hn₁ : n^1498 ≤ t := (Nat.pow_le_pow_right (by omega) (by decide : 1498≤2998)).trans hs
  have hn₂ : n ≤ n^1498 := Nat.le_self_pow (by decide) _
  have hn₃ : log n ≤ log t :=
    Real.log_le_log (by positivity) (by exact_mod_cast hn₂.trans hn₁)
  have hx : log t ≤ (log n)^2 := log_cross hn' ht (by omega) (by norm_num;linarith only [hl])
  have hv₁ := h.1
  have hv₂ : ((v^142:ℕ):ℝ) ≤ (log t)^(Jc a) := by
    rw [Jc,pow_mul,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity)
      (h.2.2.2.1.trans (pow_le_pow_left₀ (by linarith only [hp]) hn₃ _)) _
  have hv₃ : v^142 ≤ b := by
    have he : Jc a ≤ 2*(Ac a+1+6) := by unfold Ac;omega
    exact_mod_cast hv₂.trans ((pow_le_pow_right₀ hlog he).trans hb.2.2.1)
  have hv₄ : v ≤ n := (Nat.le_self_pow (by omega : j+200 ≠ 0) v).trans h.2.2.2.2.2
  have hv₅ : v^j ≤ n := (Nat.pow_le_pow_right (by omega) (by omega : j ≤ j+200)).trans h.2.2.2.2.2
  have hc : 20*t < n^3000 := cap_aux8 hn' hbig ht
  have hm : v^j*n^1497 ≤ n^1498 :=
    (Nat.mul_le_mul_right _ hv₅).trans_eq (pow_succ' n 1497).symm
  have hlow : (log t)^(B a) ≤ (v:ℝ) := (pow_le_pow_left₀ (by linarith only [hlog]) hx (B a)).trans
      (by rw [← pow_mul];exact (pow_le_pow_right₀ hp (by omega : 2*B a ≤ 2*(B a+6))).trans h.2.2.1)
  have he := pow_le_pow_right₀ hlog (by unfold B;omega : 1 ≤ B a)
  rw [pow_one] at he
  have hbn : b ≤ n := by
    rw [pow_mul] at hslow
    exact_mod_cast hb.2.2.2.1.trans ((pow_le_pow_left₀ (by linarith only [hlog]) hx _).trans hslow)
  refine ⟨n,v,b,j,⟨h₄,h₅,hv₁,(Nat.le_self_pow (by decide : (142:ℕ) ≠ 0) v).trans hv₃,
    hbn.trans (Nat.le_self_pow (by decide) _),Nat.pow_le_pow_right (by omega) (by decide),le_rfl,
    Nat.pow_le_pow_right (by omega) (by decide),hn₁,hlow,hv₂,tail_unit h,le_rfl,
    hbn.trans (hn₂.trans hn₁),base_fits hn' hs hbn hv₃,hm,?_,?_,hwide⟩,
    hR₀ _ (((le_max_right _ _).trans hn).trans hn₂),by exact_mod_cast h₃.trans (he.trans hlow),
    hv₄,hs,hc⟩
  · refine (Nat.mul_le_mul_right ((n^1498)^2) (Nat.pow_le_pow_left hv₄ 2)).trans ?_
    rw [← pow_mul n 1498,← pow_add]
    exact hs.trans (Nat.le_mul_of_pos_left _ (by decide : 0<100))
  · rw [← pow_mul];exact hc
end
end Barycenter.Chen

-- ChenShift
namespace Barycenter.Chen
open Real Finset Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {t a z w v b u R D E j V m y : ℕ} {F : Finset PairNat}

open Eight Ladder

def Strict2 (t u : ℕ) := 1 < u ∧ u.primeFactorsList.length ≤ 2 ∧
  ∀ p : ℕ,p.Prime → p∣u → t < p^12

def Accepted2 (t m y : ℕ) :=
  ∃ q r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧ Strict2 t (m-r)

lemma pass2_ok (ht : t < (w+1)^12) (h : Pass2 m y w) : Accepted2 t m y := by
  obtain ⟨q,r,hq,hr,hr',hd,hc,he,hp,hs⟩ := h
  have hg (l : ℕ) (hl : Nat.Prime l) (hu : l ∣ m-r) : w+1 ≤ l :=
    lt_of_not_ge (fun hlt => hp.2 l (Nat.mem_primesLE.mpr ⟨hlt,hl⟩) hu)
  exact ⟨q,r,hq,hr,hr',hd,hc,he,hp.1,hs,
    fun p h₁ h₂ => ht.trans_le (Nat.pow_le_pow_left (hg p h₁ h₂) _)⟩

def weak2 (t u : ℕ) := (grid t).filter fun x =>
  Triple.box t u x.1 x.2 ∧ Clean x.1 x.2 ∧ ¬Accepted2 t x.1 x.2

lemma weak2_board (t u : ℕ) : Board t u (weak2 t u) := by
  intro x hx
  obtain ⟨_,hh,hg,_⟩ := mem_filter.mp hx
  exact ⟨hh,hg⟩

theorem weak2_bound (hI : Five.Input3) (hs : Signal) (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
      ((weak2 t u).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  obtain ⟨N,hN⟩ := hs
  filter_upwards [select_sizes hI a N] with t hh u hu hu'
  obtain ⟨n,v,b,j,h,hR,hv,hvn,ht,hc⟩ := hh
  refine board2 h hR (weak2_board t u) hu hu' (hN n v t hv hvn ht hc) ?_
  intro x hx he
  obtain ⟨_,_,_,hn⟩ := mem_filter.mp hx
  have hp : 0 < n := lt_of_lt_of_le (by have := h.hv;omega : 0 < v) hvn
  have hh : t < (n^270+1)^12 := by
    refine ((Nat.le_mul_of_pos_left _ (by decide : 0<20)).trans_lt hc).trans_le
      ((Nat.pow_le_pow_right hp (by decide : 3000 ≤ 270*12)).trans ?_)
    rw [pow_mul];exact Nat.pow_le_pow_left (Nat.le_succ _) _
  exact hn (pass2_ok hh he)


def deficient2 (t : ℕ) := weak2 t (6*t) ∪ weak2 t (11*t)

theorem few_deficient2 (hI : Five.Input3) (hs : Signal) (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((deficient2 t).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [weak2_bound hI hs (a+1),he.eventually_ge_atTop 2] with t h hl
  change 2 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hu : ((deficient2 t).card:ℝ) ≤ (weak2 t (6*t)).card + ((weak2 t (11*t)).card:ℝ) :=
    by exact_mod_cast card_union_le _ _
  have h₁ := h (6*t) (by omega) (by omega)
  have h₂ := h (11*t) (by omega) (by omega)
  rw [pow_succ] at h₁ h₂
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hu (show 0≤ (log t)^a*log t by positivity),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (t:ℝ))]

theorem accepted_grid2 :
    ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ, 16*t ≤ m → m ≤ 20*t → m ≤ 2*y+12 → 2*y ≤ 3*m+12 →
      Clean m y → (m,y)∉deficient2 t → Accepted2 t m y := by
  filter_upwards [eventually_ge_atTop 16] with t ht' m y hm hm' hy hy' hg hf
  have hi : (m,y)∈grid t := mem_product.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  by_contra hc
  rcases le_total y m with h|h
  · have hb : Triple.box t (6*t) m y := ⟨ht',hm,hm',hy,hy',Or.inl ⟨h,rfl⟩⟩
    exact hf (mem_union_left _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))
  have hb : Triple.box t (11*t) m y := ⟨ht',hm,hm',hy,hy',Or.inr ⟨h,rfl⟩⟩
  exact hf (mem_union_right _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))

def exceptions2 (t : ℕ) := cases14.biUnion fun a =>
  (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient2 t

lemma exceptions2_count {t : ℕ} (ht : 16 ≤ t) : (exceptions2 t).card ≤ 14*(deficient2 t).card := by
  have h (a : ℕ × ℕ) (_ : a∈cases14) :
      ((tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient2 t).card ≤ (deficient2 t).card := by
    apply card_le_card_of_injOn (fun x : ℕ × ℕ => offset x.1 x.2 a.1 a.2) (fun _ h => (mem_filter.mp h).2)
    intro x hx y hy he
    obtain ⟨hx,h₁⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨hy,h₂⟩ := mem_filter.mp (mem_filter.mp hy).1
    have h₃ := mem_Ico.mp (mem_product.mp hx).1
    have h₄ := mem_Ico.mp (mem_product.mp hy).1
    unfold Mid at h₁ h₂
    simp only [offset,Prod.mk.injEq] at he
    apply Prod.ext <;> omega
  have hh := (card_biUnion_le (s:=cases14) (t:=fun a =>
    (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient2 t)).trans (sum_le_sum h)
  rw [sum_const,smul_eq_mul,show cases14.card=14 by unfold cases14; simp] at hh
  exact hh

theorem few_exceptions2 (hI : Five.Input3) (hs : Signal) (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((exceptions2 t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_deficient2 hI hs (A+1),he.eventually_ge_atTop 14,
    eventually_ge_atTop 16] with t h hl ht
  change 14 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hm : ((exceptions2 t).card:ℝ) ≤ 14*(deficient2 t).card := by exact_mod_cast exceptions2_count ht
  rw [pow_succ] at h
  exact (mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le A)).trans
    (by linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ ((deficient2 t).card:ℝ)*(log t)^A by positivity)])


theorem every_shift2 :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions2 t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
        ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) → Accepted2 t (2*n+2*e) (4*p+2*e+2*j-6) := by
  filter_upwards [accepted_grid2,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e j he hj hg
  have hh := hm
  unfold Mid at hh
  have hx : (n,p) ∈ tested t := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hn,hn'⟩,mem_range.mpr (by omega)⟩,hm⟩
  refine h _ _ (by omega) (by omega) (by omega) (by omega)
    ⟨by omega,by omega,hg⟩ ?_
  intro h₁
  exact hf (mem_biUnion.mpr ⟨(e,j),mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,mem_filter.mpr ⟨hx,h₁⟩⟩)

theorem within_two2 :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions2 t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧ Accepted2 t (2*n+2*e) y := by
  filter_upwards [every_shift2,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e he
  let j := 4 - ((2*p+e+1+(2*n+2*e))%3)
  have hh := hm
  unfold Mid at hh
  have hg : (2*n+2*e)%3=(4*p+2*e+2*j-6)%3 := by unfold j; omega
  exact ⟨4*p+2*e+2*j-6,by unfold Nat.dist j; omega,hg,
    h n p hn hn' hm hf e j he (by unfold j; omega) (Or.inr hg)⟩


theorem relative2 (hI : Five.Input3) (hs : Signal) (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((exceptions2 t).card:ℝ)*(log t)^A ≤ (actual t).card := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_exceptions2 hI hs (A+3),he.eventually_ge_atTop 256,actual_lower] with t h hl ht
  change 256 ≤ log t at hl
  have hp : 0 < log t := by linarith
  rw [pow_add] at h
  apply le_of_mul_le_mul_right _ (show 0 < 256*(log t)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ ((exceptions2 t).card:ℝ)*(log t)^A*(log t)^2 by positivity)]


end
end Barycenter.Chen
#print axioms Barycenter.Chen.select_sizes
#print axioms Barycenter.Chen.weak2_bound
#print axioms Barycenter.Chen.few_exceptions2
#print axioms Barycenter.Chen.every_shift2
#print axioms Barycenter.Chen.within_two2
#print axioms Barycenter.Chen.relative2
