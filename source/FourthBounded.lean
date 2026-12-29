-- Three genuine primes and a fourth with a fixed multiplicity bound.
-- Partial result. Compile FourthLocal first.
import FourthLocal

-- CombinePlane
namespace Barycenter.Combine
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 8192
variable {t u z m y w : ℕ} {F : Finset (ℕ × ℕ)}

def Board (t u : ℕ) (F : Finset (ℕ × ℕ)) := ∀ x∈F, Triple.box t u x.1 x.2 ∧ Clean x.1 x.2
def edgeN (t : ℕ) := 100*t
def flipY (t : ℕ) (x : ℕ × ℕ) := (x.1,edgeN t-x.2)
def aWeight (t : ℕ) (F : Finset (ℕ × ℕ)) (j k : ℕ) : ℝ :=
  if (j,k)∈F.image (flipY t) then 1 else 0
def bWeight (t u z : ℕ) (i k : ℕ) : ℝ :=
  if i∈Triple.segment t u ∧ edgeN t-k-i ∈ whole t then
    ‖pwgt z i‖*‖pwgt z (edgeN t-k-i)‖ else 0
def cWeight (t z : ℕ) (i j : ℕ) : ℝ :=
  if j-i∈whole t then ‖pwgt z (j-i)‖ else 0

lemma Board.in_grid (h : Board t u F) : F ⊆ grid t := by
  intro x hx
  have hh := (h x hx).1
  unfold Triple.box at hh
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩

lemma Board.image (h : Board t u F) : F.image (flipY t) ⊆ pairs (edgeN t) := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  have hh := (h v hv).1
  unfold Triple.box at hh
  simp only [flipY,pairs,mem_product,mem_range,edgeN]
  omega

lemma Board.inj (h : Board t u F) : Set.InjOn (flipY t) F := by
  intro x hx y hy he
  have h₁ := (h x hx).1
  have h₂ := (h y hy).1
  unfold Triple.box at h₁ h₂
  simp only [flipY,Prod.mk.injEq,edgeN] at he
  apply Prod.ext <;> omega

lemma Board.early (h : Board t u F) (z : ℕ) (x : Index) (hv : value x ≤ edgeN t) :
    density (aWeight t F) (bWeight t u z) (cWeight t z) x = 0 := by
  obtain ⟨⟨j,k⟩,i⟩ := x
  change i+j+k ≤ edgeN t at hv
  by_cases h₁ : (j,k)∈F.image (flipY t)
  · obtain ⟨v,hv',he⟩ := mem_image.mp h₁
    by_cases h₂ : i∈Triple.segment t u
    · have hh := (h v hv').1
      have hu := inside hh h₂
      unfold Triple.box at hh
      simp only [flipY,Prod.mk.injEq] at he
      unfold edgeN at he hv
      omega
    simp [density,bWeight,h₂]
  simp [density,aWeight,h₁]

def boardPlane (h : Board t u F) (z : ℕ) : Plane (edgeN t) (edgeN t) where
  A := aWeight t F
  B := bWeight t u z
  C := cWeight t z
  pos := by
    intro x _
    unfold density aWeight bWeight cWeight
    split_ifs <;> positivity
  early := fun x _ => h.early z x

lemma bounded (h : Board t u F) (ht : 16 ≤ t) (hu : u ≤ 12*t) (z : ℕ) :
    Bound (boardPlane h z) 1 ((4*log t)^2) (4*log t) := by
  have hp := Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega) : (1:ℝ) ≤ t)
  have he := psmall ht z
  refine ⟨by norm_num,sq_nonneg _,by positivity,?_,?_,?_⟩
  · intro j _ k _
    change |aWeight _ _ _ _| ≤ 1
    unfold aWeight
    split <;> simp
  · intro i _ k _
    change |bWeight _ _ _ _ _| ≤ _
    unfold bWeight
    split
    next h =>
      have := mem_Ioc.mp h.1
      rw [abs_of_nonneg (by positivity),sq]
      exact mul_le_mul (he i (mem_Icc.mpr ⟨by omega,by omega⟩)) (he _ h.2) (norm_nonneg _) (by positivity)
    rw [abs_zero];positivity
  intro i _ j _
  change |cWeight _ _ _ _| ≤ _
  unfold cWeight
  split
  next h => rw [abs_of_nonneg (norm_nonneg _)];exact he _ h
  rw [abs_zero];positivity

end
end Barycenter.Combine

-- CombineSum
namespace Barycenter.Combine
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 8192
variable {t u z m y w : ℕ} {F : Finset (ℕ × ℕ)}

lemma row_identity (h : Board t u F) (z : ℕ) (P : SetN)
    {x : ℕ × ℕ} (hx : x∈F) :
    ∑ i∈range (edgeN t),
      density (aWeight t F) (bWeight t u z) (cWeight t z) (flipY t x,i) *
        test (validHit (edgeN t) (value (flipY t x,i)) P ∅) =
      (trueMass u t x.1 x.2 z).val P ∅ := by
  obtain ⟨m,y⟩ := x
  have hh : Triple.box t u m y := (h _ hx).1
  have hy : y ≤ edgeN t := by unfold Triple.box at hh; unfold edgeN; omega
  have hs : Triple.segment t u ⊆ range (edgeN t) := by
    intro i hi
    have := mem_Ioc.mp hi
    rw [mem_range]
    unfold Triple.box at hh
    unfold edgeN
    omega
  have hv (i : ℕ) : validHit (edgeN t) (value (flipY t (m,y),i)) P ∅ ↔
      validHit y (m+i) P ∅ := by
    have he (l : ℕ) : value (flipY t (m,y),i) ≡ edgeN t [MOD l] ↔ m+i ≡ y [MOD l] := by
      change i+m+(edgeN t-y) ≡ edgeN t [MOD l] ↔ _
      rw [add_comm i m]
      constructor
      · intro h₁
        apply Nat.ModEq.add_right_cancel' (edgeN t-y)
        rwa [Nat.add_sub_of_le hy]
      intro h₁
      simpa only [Nat.add_sub_of_le hy] using h₁.add_right (edgeN t-y)
    simp only [validHit,he]
  have ha : aWeight t F m (edgeN t-y)=1 :=
    ite_eq_left (show (m,edgeN t-y)∈F.image (flipY t) from mem_image_of_mem _ hx)
  rw [← sum_subset hs]
  · simp only [trueMass,measured,empty_union]
    apply sum_congr rfl
    intro i hi
    obtain ⟨_,_,_,_,h₁,h₂,_⟩ := inside hh hi
    rw [hv]
    simp only [density,flipY,ha,bWeight,cWeight,Nat.sub_sub_self hy,hi,h₁,h₂,and_self,
      ite_true,one_mul,trueW]
    ring
  intro i _ hi
  simp [density,bWeight,hi]

lemma full_identity (h : Board t u F) (z : ℕ) (P : SetN) :
    (boardPlane h z).raw.val P ∅ = ∑ x∈F,(trueMass u t x.1 x.2 z).val P ∅ := by
  simp only [Plane.raw,boardPlane,measured,prism,empty_union,sum_product]
  rw [← sum_subset h.image]
  · rw [sum_image h.inj]
    exact sum_congr rfl (fun x hx => row_identity h z P hx)
  intro x _ hx
  simp [density,aWeight,hx]

lemma split_identity (h : Board t u F) (z : ℕ) (P V : SetN) :
    ((boardPlane h z).thin P).val V ∅ = ∑ x∈F,(trueMass u t x.1 x.2 z).val (P∪V) ∅ := by
  rw [← full_identity h z (P ∪ V)]
  simp only [Plane.thin,Plane.raw,measured,empty_union]

end
end Barycenter.Combine

-- CombinePass
namespace Barycenter.Combine
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 8192
variable {t u z m y w : ℕ} {F : Finset (ℕ × ℕ)}


def Pass (m y w : ℕ) :=
  ∃ q r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧ Rough w.primesLE (m-r)

lemma prime_of_weight {i : ℕ} (h : pwgt z i ≠ 0) : i.Prime := by
  by_contra hn
  simp [pwgt,primeOnly,hn] at h

lemma pass_of {i : ℕ} (h : Triple.box t u m y) (hi : i∈Triple.segment t u)
    (he : i≠y/2) (hf : trueW z m y i ≠ 0)
    (hh : validHit y (m+i) w.primesLE ∅) : Pass m y w := by
  obtain ⟨_,hm,hy,hc,_,_,hr,hl⟩ := inside h hi
  unfold trueW at hf
  obtain ⟨hg,h₃⟩ := mul_ne_zero_iff.mp hf
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hg
  refine ⟨i,y-i,⟨hm,prime_of_weight (norm_ne_zero_iff.mp h₁),
    prime_of_weight (norm_ne_zero_iff.mp h₂)⟩,hr,prime_of_weight (norm_ne_zero_iff.mp h₃),
      by omega,hc,by omega,hl,?_⟩
  intro p hp hd
  apply hh.1 p hp
  exact ((Nat.modEq_iff_dvd' (by omega : y ≤ m+i)).mpr
    (by rwa [show m+i-y=m-(y-i) by omega])).symm

lemma cost_failure (h : Triple.box t u m y) (hw : ¬Pass m y w) (z : ℕ) :
    (trueMass u t m y z).val w.primesLE ∅ ≤ (4*log t)^3 := by
  have ht := h.1
  have hp := log_nonneg (by exact_mod_cast (show 1 ≤ t by omega) : (1:ℝ) ≤ t)
  simp only [trueMass,measured,empty_union]
  have he (i : ℕ) (hi : i∈Triple.segment t u) :
      trueW z m y i * test (validHit y (m+i) w.primesLE ∅) ≤
        if i=y/2 then (4*log t)^3 else 0 := by
    by_cases hh : validHit y (m+i) w.primesLE ∅
    · rw [test,ite_eq_left hh,mul_one]
      split
      next =>
        obtain ⟨ha,_,_,_,hb,hc,_⟩ := inside h hi
        have hs := psmall ht z
        unfold trueW
        rw [pow_succ,pow_two]
        exact mul_le_mul (mul_le_mul (hs _ ha) (hs _ hb) (norm_nonneg _) (by positivity))
          (hs _ hc) (norm_nonneg _) (by positivity)
      next h₁ =>
        exact le_of_eq (Classical.byContradiction fun hn => hw (pass_of h hi h₁ hn hh))
    rw [test,ite_eq_right hh,mul_zero]
    split <;> positivity
  refine (sum_le_sum he).trans ?_
  rw [sum_ite_eq']
  split <;> first | exact le_rfl | positivity

end
end Barycenter.Combine

-- CombineStages
namespace Barycenter.Combine
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 8192
variable {t u z m y w : ℕ} {F : Finset (ℕ × ℕ)}

variable {b A k R : ℕ}

def scaleFactor (t : ℕ) := (4*log t)^3
def lossMain (t z : ℕ) := (t:ℝ)/(9600*(log z)^4)
def priceMain (t b k R : ℕ) := price (edgeN t) R b k 1 ((4*log t)^2) (4*log t)
def loss8 (t b R : ℕ) :=
  ((edgeN t:ℝ))^24*(1*(4*log t)^2*(4*log t))^8*(256*Real.exp 4352)*(log R)^256/b
def window (t u : ℕ) := 16 ≤ t ∧ t ≤ u ∧ u ≤ 12*t

structure Stages (t z b k R w A : ℕ) : Prop where
  h0 : ready t A z
  h1 : 16 ≤ b
  h2 : b ≤ z
  h3 : b ≤ w
  h4 : w ≤ R
  h5 : b^130*z^89 ≤ t
  h6 : b^k*w^130 ≤ R
  h7 : 6000*b*(R^8)^2 ≤ edgeN t

lemma first_stage (h : Board t u F) (hw : window t u) (hs : Stages t z b k R w A) :
    (F.card:ℝ)*lossMain t z ≤
      ((boardPlane h z).thin b.primesLE).val ∅ ∅ + ((b^130:ℕ):ℝ)^2*unitPrice t A := by
  have hz := hs.h0.2.2.1
  have hd : b^130 ≤ t := (Nat.le_mul_of_pos_right _ (by positivity : 0 < z^89)).trans hs.h5
  have hh (x : ℕ × ℕ) (hx : x∈F) :=
    true_lower (h x hx).1 (h x hx).2 hz hs.h5 (Nat.primesLE_mono hs.h2)
      (show 2 ≤ b by have := hs.h1;omega) (Subset.refl _) le_rfl
  have he := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at he
  rw [split_identity,union_empty]
  exact he.trans (add_le_add_right (total_budget hs.h0 hw.2.1 hw.2.2 hd F h.in_grid) _)

lemma second_stage (h : Board t u F) (hu : window t u) (hs : Stages t z b k R w A)
    (hf : ∀ x∈F,¬Pass x.1 x.2 w) :
    ∃ L : ℝ, L^8 ≤ loss8 t b R ∧
      ((boardPlane h z).thin b.primesLE).val ∅ ∅/(36*(log w)^4) ≤
        (F.card:ℝ)*scaleFactor t + (L + priceMain t b k R) := by
  let P := w.primesLE \ b.primesLE
  have hv (i : ℕ) (hi : i∈P) : b < i ∧ i ≤ w := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    have hh := Nat.mem_primesLE.mp h₁
    exact ⟨lt_of_not_ge fun he => h₂ (Nat.mem_primesLE.mpr ⟨he,hh.2⟩),hh.1⟩
  have hp : medium P b R := ⟨fun _ h => (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2,
    fun i hi => ⟨(hv i hi).1,(hv i hi).2.trans hs.h4⟩⟩
  have hw := hs.h1.trans hs.h3
  have he := thin_lower hp hs.h1 (hw.trans hs.h4) (hs.h3.trans hs.h4) hs.h6 hs.h7
    (bounded h hu.1 hu.2.2 z) hw (fun i hi => (hv i hi).2) le_rfl
  refine ⟨_,he.2,he.1.trans (add_le_add_left ?_ _)⟩
  rw [split_identity,show b.primesLE ∪ P = w.primesLE from
    union_sdiff_of_subset (Nat.primesLE_mono hs.h3)]
  have hh := sum_le_sum (s:=F) fun x hx => cost_failure (h x hx).1 (hf x hx) z
  rwa [sum_const,nsmul_eq_mul] at hh

end
end Barycenter.Combine

-- CombineScales
namespace Barycenter.Combine
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 8192
variable {t u z m y w : ℕ} {F : Finset (ℕ × ℕ)}


def B (a : ℕ) := 8*a+400
def J (a : ℕ) := (2*(B a+6)+2)*130
def K (a : ℕ) := 2*J a+a+16

structure Fit (t a z b k R w : ℕ) : Prop extends Stages t z b k R w (K a) where
  lb : (log t)^(B a) ≤ (b:ℝ)
  ub : ((b^130:ℕ):ℝ) ≤ (log t)^(J a)
  tailb : tail b k ≤ 1/(b:ℝ)
  rt : R ≤ t
  tw : t < (w+1)^2100

lemma choose_w (W : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ w : ℕ, W ≤ w ∧ 6000 ≤ w ∧ w^2100 ≤ t ∧ t < (w+1)^2100 := by
  let V := max W 6000
  filter_upwards [eventually_ge_atTop (V^2100)] with t ht
  rcases select_level t 2100 (by decide) with h|⟨w,_,hw,hw'⟩
  · exact False.elim (h.not_ge ((Nat.pow_le_pow_left
      (by unfold V;omega : 8 ≤ V) 2100).trans ht))
  have hv : V ≤ w := by
    by_contra! hh
    exact hw'.not_ge ((Nat.pow_le_pow_left hh 2100).trans ht)
  exact ⟨w,(le_max_left _ _).trans hv,(le_max_right _ _).trans hv,hw,hw'⟩

lemma first_level (a : ℕ) : ∀ᶠ t : ℕ in atTop, ∃ z k : ℕ, Level t z k (K a) ∧ ready t (K a) z := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 (primes_fourier (K a))
  filter_upwards [eventually_ge_atTop n₀,eventually_ge_atTop 16,level_exists (K a)] with t ht ht' h
  let A := K a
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
    _ ≤ 32000*((32*(t:ℝ))/(log t)^A) := by gcongr
    _ = scaleD t A := by unfold scaleD; ring



lemma log_cross {t w e : ℕ} (hw' : 6000 ≤ w) (ht : t<(w+1)^e) (ht' : 16 ≤ t)
    (hl : 2*(e:ℝ) ≤ log w) : log t ≤ (log w)^2 := by
  have h₀ : t ≤ w^(2*e) := by
    rw [pow_mul]
    exact ht.le.trans (Nat.pow_le_pow_left (by nlinarith only [hw']) _)
  have he := Real.log_le_log (by positivity : 0 < (t:ℝ)) (by exact_mod_cast h₀ : (t:ℝ) ≤ (w:ℝ)^(2*e))
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at he
  exact he.trans ((mul_le_mul_of_nonneg_right hl
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ w by omega)))).trans_eq (sq _).symm)

end
end Barycenter.Combine

-- CombineFit
namespace Barycenter.Combine
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 8192
variable {t u z m y w : ℕ} {F : Finset (ℕ × ℕ)}

lemma select_fit (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∃ z b k R w : ℕ, Fit t a z b k R w := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨W,hW⟩ := eventually_atTop.mp ((level_exists (B a)).and (hg.eventually_ge_atTop 4200))
  filter_upwards [first_level a,choose_w W] with t h₁ h₂
  obtain ⟨z,k',hz,hr⟩ := h₁
  obtain ⟨w,hw,hw',hs,ht⟩ := h₂
  obtain ⟨⟨b,k,hb⟩,hl⟩ := hW w hw
  have h := hb w le_rfl (by omega)
  change 4200 ≤ log w at hl
  have hl' := hr.2.1
  have hlog : 1 ≤ log t := by linarith only [hl']
  have hp : 1 ≤ log w := by linarith only [hl]
  have hw₁ : w^131 ≤ t := (Nat.pow_le_pow_right (by omega) (by decide : 131≤2100)).trans hs
  have hw₂ : w ≤ w^131 := Nat.le_self_pow (by decide) _
  have hw₃ : log w ≤ log t :=
    Real.log_le_log (by positivity) (by exact_mod_cast hw₂.trans hw₁)
  have hx : log t ≤ (log w)^2 := log_cross hw' ht hr.1 (by norm_num;exact hl)
  have hb₁ := h.1
  have hb₂ : ((b^130:ℕ):ℝ) ≤ (log t)^(J a) := by
    rw [J,pow_mul,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity)
      (h.2.2.2.1.trans (pow_le_pow_left₀ (by linarith only [hp]) hw₃ _)) _
  have hb₃ : b^130 ≤ z := by
    have he : J a ≤ 2*(K a+6) := by unfold K;omega
    exact_mod_cast hb₂.trans ((pow_le_pow_right₀ hlog he).trans hz.2.2.1)
  have hb₄ : b ≤ w := (Nat.le_self_pow (by omega : k+200 ≠ 0) b).trans h.2.2.2.2.2
  have hb₅ : b^k ≤ w := (Nat.pow_le_pow_right (by omega) (by omega : k ≤ k+200)).trans h.2.2.2.2.2
  have hz' := hz.1
  refine ⟨z,b,k,w^131,w,⟨⟨hr,hb₁,(Nat.le_self_pow (by decide : (130:ℕ) ≠ 0) b).trans hb₃,hb₄,hw₂,?_,?_,?_⟩,
    ?_,hb₂,tail_unit h,hw₁,ht⟩⟩
  · refine (Nat.mul_le_mul_right _ hb₃).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by omega) (by omega : 89+1≤k'+200)).trans hz.2.2.2.2.2
  · exact (Nat.mul_le_mul_right _ hb₅).trans_eq (pow_succ' w 130).symm
  · refine (Nat.mul_le_mul_right (((w^131)^8)^2) (Nat.mul_le_mul hw' hb₄)).trans ?_
    rw [← sq,← pow_mul,← pow_mul,← pow_add]
    exact ((Nat.pow_le_pow_right (by omega) (by decide : 2+131*8*2 ≤ 2100)).trans hs).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0<100))
  · exact (pow_le_pow_left₀ (by linarith only [hlog]) hx (B a)).trans
      (by rw [← pow_mul];exact (pow_le_pow_right₀ hp (by omega : 2*B a ≤ 2*(B a+6))).trans h.2.2.1)

end
end Barycenter.Combine

-- CombineLoss
namespace Barycenter.Combine
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 8192
variable {t u z m y w : ℕ} {F : Finset (ℕ × ℕ)}

variable {a b k R : ℕ}
def toler (t a : ℕ) := (t:ℝ)^3/(log t)^(a+12)

structure Large (t : ℕ) : Prop where
  h₁ : (10:ℝ)^14 ≤ log t
  h₂ : (100:ℝ)^24*64^8*(256*Real.exp 4352) ≤ log t
  h₃ : 6*(100:ℝ)^3*64*Real.exp 17 ≤ log t
  h₄ : (log t)^12 ≤ (t:ℝ)

lemma large_eventually : ∀ᶠ t : ℕ in atTop, Large t := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually_ge_atTop (10^14),hg.eventually_ge_atTop
    (100^24*64^8*(256*Real.exp 4352)),hg.eventually_ge_atTop
      (6*100^3*64*Real.exp 17),Twin.slow 12] with t h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

lemma squeeze {c T L d : ℝ} {n p : ℕ} (hc : c ≤ L) (ht : 0 ≤ T) (hl : 1 ≤ L)
    (h : L^(n+1+p) ≤ d) : c*T*L^p/d ≤ T/L^n := by
  have hp : 0 < L := by linarith
  have hd : 0 < d := lt_of_lt_of_le (by positivity) h
  rw [div_le_div_iff₀ hd (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h ht)
  rw [pow_add,pow_succ]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc ht) (by positivity : 0 ≤ L^p)) (by positivity : 0 ≤ L^n)).trans_eq (by ring)

lemma loss_shrinks (h : Fit t a z b k R w) (hl : Large t) {L : ℝ} (he : L^8 ≤ loss8 t b R) :
    L ≤ toler t a := by
  let V := log t
  have hv : 1 ≤ V := by unfold V;linarith [hl.h₁]
  have hp : 0 < V := by linarith
  have hR := h.h1.trans (h.h3.trans h.h4)
  have hr : 0 ≤ log R := log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
  have hrr : log R ≤ V := log_le_log (by positivity) (by exact_mod_cast h.rt)
  have hd := (pow_le_pow_right₀ hv (by unfold B;omega :
    (a+12)*8+1+280 ≤ B a)).trans h.lb
  refine le_of_pow_le_pow_left₀ (by decide : (8:ℕ)≠0) (by unfold toler; have : 0<log t:=hp; positivity)
    (he.trans ?_)
  have hu := squeeze hl.h₂ (by positivity : 0 ≤ (t:ℝ)^24) hv hd
  unfold loss8 edgeN
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrr 256)
    (by positivity : 0 ≤ (100*(t:ℝ))^24*(1*(4*log t)^2*(4*log t))^8*(256*Real.exp 4352))
      |> fun hv => div_le_div_of_nonneg_right hv (by positivity : 0 ≤ (b:ℝ))) ?_
  refine le_trans (le_of_eq ?_) (hu.trans_eq ?_)
  · unfold V; ring
  unfold toler
  rw [div_pow,← pow_mul,← pow_mul]

lemma price_shrinks (h : Fit t a z b k R w) (hl : Large t) :
    priceMain t b k R ≤ toler t a := by
  have hv : 1 ≤ log t := by linarith [hl.h₁]
  have hp : 0 < log t := by linarith
  have hR := h.h1.trans (h.h3.trans h.h4)
  have hr : 0 ≤ log R := log_nonneg (by exact_mod_cast (show 1 ≤ R by omega))
  have hrr : log R ≤ log t := log_le_log (by positivity) (by exact_mod_cast h.rt)
  have hd := (pow_le_pow_right₀ hv (by unfold B;omega : a+12+1+4 ≤ B a)).trans h.lb
  refine le_trans ?_ (squeeze hl.h₃ (by positivity : 0 ≤ (t:ℝ)^3) hv hd)
  unfold priceMain price edgeN
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have ht := tail_pos b k
  calc
    _ ≤ 6*(100*(t:ℝ))^3*(1*(4*log t)^2*(4*log t))*(1/(b:ℝ)) * (Real.exp 17 * log t) := by
      have := h.tailb
      gcongr
    _ = _ := by ring

lemma budget_shrinks (h : Fit t a z b k R w) (hl : Large t) :
    ((b^130:ℕ):ℝ)^2*unitPrice t (K a) ≤ toler t a := by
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

end
end Barycenter.Combine

-- CombineBoard
namespace Barycenter.Combine
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 8192
variable {t u z m y w : ℕ} {F : Finset (ℕ × ℕ)}

variable {a b k R : ℕ}

lemma economy {L T F V : ℝ} (hl : 10^14 ≤ L) (ht : L^12 ≤ T)
    (hf : 0 ≤ F) (hv : 0 ≤ V)
    (he : F*(T/(9600*L^4)) ≤ 36*L^4*(F*(4*L)^3 + (V+V))+V) :
    F*T ≤ L^12*V := by
  have hp : 1 ≤ L := by linarith
  have hp' : 0 < L := by linarith
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  have hh : 2*(36*L^4*(F*(4*L)^3)*(9600*L^4)) ≤ F*T := by
    have h₀ : 2*36*64*9600*L^11 ≤ T := by
      refine le_trans ?_ ht
      rw [show L^12=L^11*L from pow_succ _ 11,mul_comm (L^11)]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left h₀ hf]
  have h₁ : 2*(36*L^4*(V+V)+V)*(9600*L^4) ≤ L^12*V := by
    have h₂ := pow_le_pow_right₀ hp (by decide : (4:ℕ) ≤ 8)
    have h₃ := pow_le_pow_right₀ hp (by decide : (9:ℕ) ≤ 12)
    have hu := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ L^8)
    linarith [mul_le_mul_of_nonneg_right h₂ hv,mul_le_mul_of_nonneg_right h₃ hv,
      mul_le_mul_of_nonneg_right hu hv, show 0 ≤ L^8*V by positivity]
  linarith only [he,hh,h₁]

theorem board_estimate (h : Board t u F) (hu : window t u) (hs : Fit t a z b k R w)
    (hl : Large t) (hf : ∀ x∈F,¬Pass x.1 x.2 w) :
    (F.card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  have ht := hu.1
  have hp : 0 < log t := by linarith [hl.h₁]
  have hz := hs.h0.2.2.1
  have hz' : z ≤ t := (Nat.le_self_pow (by decide : (88:ℕ) ≠ 0) _).trans hs.h0.2.2.2.1
  have hw := hs.h1.trans hs.h3
  have hw' : w ≤ t := hs.h4.trans hs.rt
  have hz₁ : 0 < log z := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hw₁ : 0 < log w := log_pos (by exact_mod_cast (show 1 < w by omega))
  have hz₂ := log_le_log (by positivity : 0 < (z:ℝ)) (by exact_mod_cast hz' : (z:ℝ) ≤ t)
  have hw₂ := log_le_log (by positivity : 0 < (w:ℝ)) (by exact_mod_cast hw' : (w:ℝ) ≤ t)
  have hv : 0 ≤ toler t a := by unfold toler; positivity
  have h₁ := first_stage h hu hs.toStages
  obtain ⟨L,hL,h₂⟩ := second_stage h hu hs.toStages hf
  have he := h₂.trans (add_le_add_right (add_le_add (loss_shrinks hs hl hL)
    (price_shrinks hs hl)) _)
  rw [div_le_iff₀ (by positivity),mul_comm _ (36*(log w)^4)] at he
  have hev : ((boardPlane h z).thin b.primesLE).val ∅ ∅ ≤
      36*(log t)^4*((F.card:ℝ)*(4*log t)^3+(toler t a+toler t a)) := by
    unfold scaleFactor at he
    exact he.trans (by gcongr)
  have h₀ : (t:ℝ)/(9600*(log t)^4) ≤ lossMain t z := by unfold lossMain;gcongr
  have hh := (mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) F.card)).trans
    (h₁.trans (add_le_add hev (budget_shrinks hs hl)))
  have hh' := economy hl.h₁ hl.h₄ (Nat.cast_nonneg _) hv hh
  unfold toler at hh'
  rw [pow_add,← mul_div_assoc,le_div_iff₀ (by positivity)] at hh'
  apply le_of_mul_le_mul_right _ (show 0 < (t:ℝ)*(log t)^12 by positivity)
  linarith only [hh']

end
end Barycenter.Combine

-- CombineWeak
namespace Barycenter.Combine
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 8192
variable {t u z m y w : ℕ} {F : Finset (ℕ × ℕ)}


def StrictRough (t u : ℕ) := 1 < u ∧ u.primeFactorsList.length ≤ 2100 ∧
  ∀ p : ℕ,p.Prime → p∣u → t < p^2100

def Accepted (t m y : ℕ) :=
  ∃ q r : ℕ, Pair m q ∧ r < m ∧ r.Prime ∧ q ≠ r ∧ Mid m q ∧ q+r=y ∧ StrictRough t (m-r)

lemma from_pass (hw : 20 ≤ w) (ht : t < (w+1)^2100) (hm : m ≤ 20*t) (h : Pass m y w) :
    Accepted t m y := by
  obtain ⟨q,r,hq,hr,hr',hd,hc,he,hp⟩ := h
  have hg (l : ℕ) (hl : Nat.Prime l) (hu : l ∣ m-r) : w+1 ≤ l :=
    lt_of_not_ge (fun hlt => hp.2 l (Nat.mem_primesLE.mpr ⟨hlt,hl⟩) hu)
  refine ⟨q,r,hq,hr,hr',hd,hc,he,hp.1,?_,
    fun p h₁ h₂ => ht.trans_le (Nat.pow_le_pow_left (hg p h₁ h₂) _)⟩
  have hprod (xs : List ℕ) (hx : ∀ l ∈ xs,w+1 ≤ l) : (w+1)^xs.length ≤ xs.prod := by
    induction xs with
    | nil => simp
    | cons l xs ih =>
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (hx l (by simp)) (ih (fun i hi => hx i (by simp [hi])))
  have hlow : (w+1)^(m-r).primeFactorsList.length ≤ m-r := by
    refine (hprod _ ?_).trans_eq (Nat.prod_primeFactorsList (by omega : m-r ≠ 0))
    exact fun l hl => hg l (Nat.prime_of_mem_primeFactorsList hl) (Nat.dvd_of_mem_primeFactorsList hl)
  have hu : m < (w+1)^2101 := by
    rw [show 2101=2100+1 by decide,pow_succ']
    exact hm.trans_lt ((Nat.mul_lt_mul_of_pos_left ht (by decide : 0 < 20)).trans_le (Nat.mul_le_mul_right _ (by omega)))
  by_contra! hle
  exact hu.not_ge ((Nat.pow_le_pow_right (by omega) hle).trans (hlow.trans (Nat.sub_le _ _)))

def weak (t u : ℕ) := (grid t).filter fun x =>
  Triple.box t u x.1 x.2 ∧ Clean x.1 x.2 ∧ ¬Accepted t x.1 x.2

lemma weak_board (t u : ℕ) : Board t u (weak t u) := by
  intro x hx
  obtain ⟨_,hh,hg,_⟩ := mem_filter.mp hx
  exact ⟨hh,hg⟩

theorem weak_bound (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
      ((weak t u).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  filter_upwards [select_fit a,large_eventually] with t hh hl u hu hu'
  obtain ⟨z,b,k,R,w,h⟩ := hh
  have hp : 1 ≤ log t := by linarith [hl.h₁]
  have hb : (20:ℝ) ≤ b := by
    have hv := pow_le_pow_right₀ hp (by unfold B;omega : 1 ≤ B a)
    rw [pow_one] at hv
    exact (by linarith [hl.h₁] : (20:ℝ) ≤ log t).trans (hv.trans h.lb)
  have hw : 20 ≤ w := le_trans (by exact_mod_cast hb : 20 ≤ b) h.h3
  refine board_estimate (weak_board t u) ⟨h.h0.1,hu,hu'⟩ h hl ?_
  intro x hx he
  obtain ⟨_,hb,_,hn⟩ := mem_filter.mp hx
  exact hn (from_pass hw h.tw hb.2.2.1 he)

end
end Barycenter.Combine

-- CombineParent
namespace Barycenter.Combine
open Finset Real Filter Triple Weigh LocalFourth Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 8192
variable {t u z m y w : ℕ} {F : Finset (ℕ × ℕ)}

def deficient (t : ℕ) := weak t (6*t) ∪ weak t (11*t)

theorem few_deficient (a : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((deficient t).card:ℝ)*(log t)^a ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [weak_bound (a+1),he.eventually_ge_atTop 2] with t h hl
  change 2 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hu : ((deficient t).card:ℝ) ≤ (weak t (6*t)).card + ((weak t (11*t)).card:ℝ) :=
    by exact_mod_cast card_union_le _ _
  have h₁ := h (6*t) (by omega) (by omega)
  have h₂ := h (11*t) (by omega) (by omega)
  rw [pow_succ] at h₁ h₂
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hu (show 0≤ (log t)^a*log t by positivity),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (t:ℝ))]

theorem accepted_grid :
    ∀ᶠ t : ℕ in atTop, ∀ m y : ℕ, 16*t ≤ m → m ≤ 20*t → m ≤ 2*y+12 → 2*y ≤ 3*m+12 →
      Clean m y → (m,y)∉deficient t → Accepted t m y := by
  filter_upwards [eventually_ge_atTop 16] with t ht' m y hm hm' hy hy' hg hf
  have hi : (m,y)∈grid t := mem_product.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  by_contra hc
  rcases le_total y m with h|h
  · have hb : Triple.box t (6*t) m y := ⟨ht',hm,hm',hy,hy',Or.inl ⟨h,rfl⟩⟩
    exact hf (mem_union_left _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))
  have hb : Triple.box t (11*t) m y := ⟨ht',hm,hm',hy,hy',Or.inr ⟨h,rfl⟩⟩
  exact hf (mem_union_right _ (mem_filter.mpr ⟨hi,hb,hg,hc⟩))

def exceptions (t : ℕ) := cases14.biUnion fun a =>
  (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient t

lemma exceptions_count {t : ℕ} (ht : 16 ≤ t) : (exceptions t).card ≤ 14*(deficient t).card := by
  have h (a : ℕ × ℕ) (_ : a∈cases14) :
      ((tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient t).card ≤ (deficient t).card := by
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
    (tested t).filter fun x => offset x.1 x.2 a.1 a.2 ∈ deficient t)).trans (sum_le_sum h)
  rw [sum_const,smul_eq_mul,show cases14.card=14 by unfold cases14; simp] at hh
  exact hh

theorem few_exceptions (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((exceptions t).card:ℝ)*(log t)^A ≤ (t:ℝ)^2 := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_deficient (A+1),he.eventually_ge_atTop 14,
    eventually_ge_atTop 16] with t h hl ht
  change 14 ≤ log t at hl
  have hp : 0 < log t := by linarith
  have hm : ((exceptions t).card:ℝ) ≤ 14*(deficient t).card := by exact_mod_cast exceptions_count ht
  rw [pow_succ] at h
  exact (mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le A)).trans
    (by linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ ((deficient t).card:ℝ)*(log t)^A by positivity)])


theorem every_shift :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions t →
      ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
        ((2*n+2*e)%3=0 ∨ (2*n+2*e)%3=(4*p+2*e+2*j-6)%3) → Accepted t (2*n+2*e) (4*p+2*e+2*j-6) := by
  filter_upwards [accepted_grid,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e j he hj hg
  have hh := hm
  unfold Mid at hh
  have hx : (n,p) ∈ tested t := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hn,hn'⟩,mem_range.mpr (by omega)⟩,hm⟩
  refine h _ _ (by omega) (by omega) (by omega) (by omega)
    ⟨by omega,by omega,hg⟩ ?_
  intro h₁
  exact hf (mem_biUnion.mpr ⟨(e,j),mem_product.mpr
    ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,mem_filter.mpr ⟨hx,h₁⟩⟩)

theorem within_two :
    ∀ᶠ t : ℕ in atTop, ∀ n p : ℕ, 8*t ≤ n → n < 10*t → Mid n p → (n,p)∉exceptions t →
      ∀ e : ℕ, e ≤ 1 → ∃ y, Nat.dist y (4*p+2*e) ≤ 2 ∧ (2*n+2*e)%3=y%3 ∧ Accepted t (2*n+2*e) y := by
  filter_upwards [every_shift,eventually_ge_atTop 16] with t h ht n p hn hn' hm hf e he
  let j := 4 - ((2*p+e+1+(2*n+2*e))%3)
  have hh := hm
  unfold Mid at hh
  have hg : (2*n+2*e)%3=(4*p+2*e+2*j-6)%3 := by unfold j; omega
  exact ⟨4*p+2*e+2*j-6,by unfold Nat.dist j; omega,hg,
    h n p hn hn' hm hf e j he (by unfold j; omega) (Or.inr hg)⟩


theorem relative (A : ℕ) : ∀ᶠ t : ℕ in atTop,
    ((exceptions t).card:ℝ)*(log t)^A ≤ (actual t).card := by
  have he := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [few_exceptions (A+3),he.eventually_ge_atTop 256,actual_lower] with t h hl ht
  change 256 ≤ log t at hl
  have hp : 0 < log t := by linarith
  rw [pow_add] at h
  apply le_of_mul_le_mul_right _ (show 0 < 256*(log t)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ ((exceptions t).card:ℝ)*(log t)^A*(log t)^2 by positivity)]


end
end Barycenter.Combine
#print axioms Barycenter.Combine.split_identity
#print axioms Barycenter.Combine.first_stage
#print axioms Barycenter.Combine.second_stage
#print axioms Barycenter.Combine.select_fit
#print axioms Barycenter.Combine.board_estimate
#print axioms Barycenter.Combine.weak_bound
#print axioms Barycenter.Combine.few_exceptions
#print axioms Barycenter.Combine.every_shift
#print axioms Barycenter.Combine.within_two
#print axioms Barycenter.Combine.relative
