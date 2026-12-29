-- Four genuine primes for every central target on typical rows, with logarithmic-scale displacement.
-- Partial result. Compile RectPrime first.
import RectPrime

-- PrimeLane
namespace Barycenter.RowsPrime
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {i j t a z w v b u R D E n m y q N k d r h e p : ℕ} {M Y S : Finset ℕ}

def lane (k h d r : ℕ) := (range h).image fun i => k*(6*d*h)+(6*d*i+r)

lemma lane_size (k h r : ℕ) (hd : 0 < d) : (lane k h d r).card = h := by
  rw [lane,card_image_of_injective,card_range]
  intro i j he
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 6*d)
    (Nat.add_right_cancel (Nat.add_left_cancel he))

lemma lane_info (hr : r < 6*d) (hy : y∈lane k h d r) :
    k*(6*d*h) ≤ y ∧ y < k*(6*d*h)+(6*d*h) ∧ y % (6*d) = r := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have hx := Nat.mul_le_mul_left (6*d) (mem_range.mp hi)
  rw [Nat.mul_succ] at hx
  refine ⟨by omega,by omega,?_⟩
  rw [show k*(6*d*h)+(6*d*i+r)=r+6*d*(k*h+i) by ring,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]

def Eligible (m y : ℕ) := m ≤ 2*y+12 ∧ 2*y ≤ 3*m+12 ∧ Clean m y
lemma clean_mod (hc : Clean m y) (hh : z%(6*d) = y%(6*d)) : Clean m z := by
  have hx : z ≡ y [MOD 6*d] := hh
  have h₁ : z%2 = y%2 := hx.of_dvd (show 2 ∣ 6*d by omega)
  have h₂ : z%3 = y%3 := hx.of_dvd (show 3 ∣ 6*d by omega)
  unfold Clean at *
  rwa [h₁,h₂]

lemma near_mesh (ht : 16 ≤ t) (hm : 16*t ≤ m) (hm' : m ≤ 20*t) (hy : Eligible m y)
    {g : ℕ} (hg : 0 < g) (hg' : g ≤ t) :
    ∃ k u : ℕ, k ≤ y/g+1 ∧ (u=6*t ∨ u=11*t) ∧
      ∀ z : ℕ, k*g ≤ z → z < k*g+g → Clean m z →
        (Triple.box t u m z ∧ Clean m z) ∧ Nat.dist z y ≤ 2*g := by
  obtain ⟨h₁,h₂,_⟩ := hy
  have hj : y/g*g ≤ y := Nat.div_mul_le_self y g
  have hj' : y < y/g*g+g := by
    have hu := Nat.mod_add_div y g
    rw [mul_comm g] at hu
    have := Nat.mod_lt y hg
    omega
  have ha : 1 ≤ y/g := (Nat.le_div_iff_mul_le hg).mpr (by omega)
  by_cases hs : 4*y ≤ 3*m
  · refine ⟨y/g+1,6*t,le_rfl,Or.inl rfl,?_⟩
    intro z hz hz' hc
    rw [Nat.succ_mul] at hz hz'
    unfold Triple.box Nat.dist
    exact ⟨⟨⟨ht,hm,hm',by omega,by omega,Or.inl ⟨by omega,rfl⟩⟩,hc⟩,by omega⟩
  by_cases hm₁ : y ≤ m
  · refine ⟨y/g-1,6*t,by omega,Or.inl rfl,?_⟩
    intro z hz hz' hc
    rw [Nat.sub_mul,one_mul] at hz hz'
    unfold Triple.box Nat.dist
    exact ⟨⟨⟨ht,hm,hm',by omega,by omega,Or.inl ⟨by omega,rfl⟩⟩,hc⟩,by omega⟩
  by_cases hs' : 4*y ≤ 5*m
  · refine ⟨y/g+1,11*t,le_rfl,Or.inr rfl,?_⟩
    intro z hz hz' hc
    rw [Nat.succ_mul] at hz hz'
    unfold Triple.box Nat.dist
    exact ⟨⟨⟨ht,hm,hm',by omega,by omega,Or.inr ⟨by omega,rfl⟩⟩,hc⟩,by omega⟩
  refine ⟨y/g-1,11*t,by omega,Or.inr rfl,?_⟩
  intro z hz hz' hc
  rw [Nat.sub_mul,one_mul] at hz hz'
  unfold Triple.box Nat.dist
  exact ⟨⟨⟨ht,hm,hm',by omega,by omega,Or.inr ⟨by omega,rfl⟩⟩,hc⟩,by omega⟩
end
end Barycenter.RowsPrime

-- PrimeMiss
namespace Barycenter.RowsPrime
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {i j t a z w v b u R D E n m y q N k d r h e p : ℕ} {M Y S : Finset ℕ}

def rich (t u m y : ℕ) := (t:ℝ) ≤ 2000000000*(log t)^4 * hits t u m y
def miss (t u : ℕ) (Y : Finset ℕ) := (range (20*t+1)).filter fun m =>
  ∀ y∈Y, (Triple.box t u m y ∧ Clean m y) ∧ ¬rich t u m y

lemma miss_card (a : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 12*t →
    ∀ Y : Finset ℕ, ((miss t u Y).card:ℝ)*Y.card*(log t)^a < (t:ℝ)^2 := by
  filter_upwards [some_cell4 a] with t h u hu hu' Y
  by_contra! he
  have hb : Board t u (miss t u Y ×ˢ Y) := by
    intro x hx
    obtain ⟨hm,hy⟩ := mem_product.mp hx
    exact ((mem_filter.mp hm).2 _ hy).1
  obtain ⟨m,hm,y,hy,h₁⟩ := h u hu hu' _ _ hb (by rw [card_product,Nat.cast_mul];exact he)
  exact ((mem_filter.mp hm).2 y hy).2 h₁

lemma total_miss {ι : Type} (I : Finset ι) (U : ι → ℕ) (L : ι → Finset ℕ) (a : ℕ)
    (h₀ : ∀ u : ℕ, t ≤ u → u ≤ 12*t → ∀ Y : Finset ℕ,
       ((miss t u Y).card:ℝ)*Y.card*(log t)^a < (t:ℝ)^2)
    (hu : ∀ i∈I,t ≤ U i ∧ U i ≤ 12*t)
    (hh : ∀ i∈I, h ≤ (L i).card) :
    ((I.biUnion fun i => miss t (U i) (L i)).card:ℝ)*h*(log t)^a ≤ (I.card:ℝ)*(t:ℝ)^2 := by
  have he := card_biUnion_le (s:=I) (t:=fun i => miss t (U i) (L i))
  have hs := log_natCast_nonneg t
  have hf := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr he : ((I.biUnion fun i => miss t (U i) (L i)).card:ℝ) ≤
      ((∑ i∈I,(miss t (U i) (L i)).card:ℕ):ℝ)) (Nat.cast_nonneg h)) (pow_nonneg hs a)
  refine hf.trans ?_
  rw [Nat.cast_sum,sum_mul,sum_mul]
  refine le_trans (b:=∑ _∈I,(t:ℝ)^2) (sum_le_sum fun i hi => ?_) ?_
  · exact le_trans (by have hh' : (h:ℝ) ≤ (L i).card := by exact_mod_cast hh i hi
                       gcongr) (h₀ _ (hu i hi).1 (hu i hi).2 (L i)).le
  rw [sum_const,nsmul_eq_mul]

end
end Barycenter.RowsPrime

-- PrimeMesh
namespace Barycenter.RowsPrime
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {i j t a z w v b u R D E n m y q N k d r h e p : ℕ} {M Y S : Finset ℕ}

abbrev Index := ℕ × ℕ × ℕ × ℕ
def batches (t D : ℕ) : Finset Index :=
  ({6*t,11*t} : Finset ℕ) ×ˢ Icc 1 D ×ˢ range (6*D) ×ˢ range (1000*D^2)
def group (h : ℕ) (i : Index) := lane i.2.2.2 h i.2.1 i.2.2.1

structure Mesh (t D h : ℕ) : Prop where
  ht : 16 ≤ t
  hd : 1 ≤ D
  hh : 0 < h
  hi : 12*D^2*h ≤ t
  lo : t ≤ 24*D^2*h

lemma groups_count (t D : ℕ) : (batches t D).card ≤ 12000*D^4 := by
  unfold batches
  rw [card_product,card_product,card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range,card_range]
  have hh : ({6*t,11*t} : Finset ℕ).card ≤ 2 := by
    simpa using (card_insert_le (6*t) ({11*t}:Finset ℕ))
  exact (Nat.mul_le_mul_right _ hh).trans_eq (by ring)

lemma batches_ok (hi : i∈({6*t,11*t} : Finset ℕ)) : t ≤ i ∧ i ≤ 12*t := by
  simp only [mem_insert,mem_singleton] at hi
  omega
lemma group_size {x : Index} (hx : x∈batches t D) : (group h x).card = h :=
  lane_size _ _ _ (mem_Icc.mp (mem_product.mp (mem_product.mp hx).2).1).1

lemma locate (hm : Mesh t D h) (hl : 16*t ≤ m) (hu : m ≤ 20*t)
    (hy : Eligible m y) (hd : 0 < d) (hd' : d ≤ D) :
    ∃ x∈batches t D, ∀ z∈group h x,
      (Triple.box t x.1 m z ∧ Clean m z) ∧ Nat.dist z y * D ≤ t ∧ z ≡ y [MOD 6*d] := by
  have hp := hm.hh
  have ht := hm.ht
  have hd₀ := hm.hd
  have h₀ : 2*(6*d*h)*D ≤ t := by
    refine le_trans ?_ hm.hi
    rw [show 12*D^2*h=2*(6*D*h)*D by ring];gcongr
  have hg : 6*d*h ≤ t := (show 6*d*h ≤ 2*(6*d*h) by omega).trans ((Nat.le_mul_of_pos_right _ hd₀).trans h₀)
  obtain ⟨k,u,hk,hu',hz⟩ := near_mesh ht hl hu hy (by positivity : 0 < 6*d*h) hg
  have hr := Nat.mod_lt y (by positivity : 0 < 6*d)
  have h₁ : y < 744*D^2*h := by
    linarith only [hm.lo,hy.2.1,hu,ht]
  have h₂ : y/(6*d*h) < 744*D^2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact h₁.trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left h (by positivity)))
  have h₃ : k < 1000*D^2 := by
    have hx : 1 ≤ D^2 := one_le_pow₀ hd₀
    omega
  refine ⟨(u,d,y%(6*d),k),mem_product.mpr ⟨by simpa using hu',mem_product.mpr
    ⟨mem_Icc.mpr ⟨hd,hd'⟩,mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),
      mem_range.mpr h₃⟩⟩⟩,?_⟩
  intro z hmem
  obtain ⟨h₄,h₅,h₆⟩ := lane_info hr hmem
  obtain ⟨h₇,h₈⟩ := hz z h₄ h₅ (clean_mod hy.2.2 h₆)
  exact ⟨h₇,(Nat.mul_le_mul_right D h₈).trans h₀,h₆⟩
end
end Barycenter.RowsPrime

-- PrimeRowsCost
namespace Barycenter.RowsPrime
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {i j t a z w v b u R D E n m y q N k d r h e p : ℕ} {M Y S : Finset ℕ}

def thin (t D h : ℕ) := (batches t D).biUnion fun x => miss t x.1 (group h x)
def cap (t b : ℕ) := ⌈(log t)^b⌉₊
def gap (t b : ℕ) := t/(12*(cap t b)^2)
def bad (t b : ℕ) := thin t (cap t b) (gap t b)

lemma good_mesh (b : ℕ) :
    ∀ᶠ t : ℕ in atTop, Mesh t (cap t b) (gap t b) ∧
      (log t)^b ≤ (cap t b:ℝ) ∧ (cap t b:ℝ) ≤ 2*(log t)^b := by
  filter_upwards [large_eventually,eventually_ge_atTop 16,Twin.slow (b*2+1)] with t hl ht hT
  have hp : 1 ≤ log t := by linarith only [hl.h₁]
  have hh : 1 ≤ (log t)^b := one_le_pow₀ hp
  have hc : (log t)^b ≤ (cap t b:ℝ) := Nat.le_ceil _
  have hc' : (cap t b:ℝ) ≤ 2*(log t)^b := by
    unfold cap
    linarith only [hh,Nat.ceil_lt_add_one (show 0 ≤ (log t)^b by linarith)]
  have hd : 1 ≤ cap t b := by exact_mod_cast hh.trans hc
  have he : 12*(cap t b)^2 ≤ t := by
    rw [pow_succ,pow_mul] at hT
    have hx := pow_le_pow_left₀ (Nat.cast_nonneg _) hc' 2
    have h₁ : 48 ≤ log t := by linarith only [hl.h₁]
    have h₂ : 12*(cap t b:ℝ)^2 ≤ t := by
      linarith only [hx,hT,mul_le_mul_of_nonneg_left h₁ (sq_nonneg ((log t)^b))]
    exact_mod_cast h₂
  have hg : 0 < 12*(cap t b)^2 := by positivity
  have hg' := Nat.div_pos he hg
  refine ⟨⟨ht,hd,hg',Nat.mul_div_le t _,?_⟩,hc,hc'⟩
  have h₀ := Nat.mod_add_div t (12*(cap t b)^2)
  have h₁ := Nat.mod_lt t hg
  have h₂ := Nat.le_mul_of_pos_right (12*(cap t b)^2) hg'
  unfold gap
  linarith only [h₀,h₁,h₂]

lemma few_bad (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((bad t b).card:ℝ)*(log t)^a ≤ t := by
  filter_upwards [large_eventually,good_mesh b,miss_card (a+b*6+1)] with t hl hg hf
  obtain ⟨hm,_,hc⟩ := hg
  have ht := hm.ht
  have h₁ := total_miss (batches t (cap t b)) Prod.fst (group (gap t b)) _ hf
    (fun _ hx => batches_ok (mem_product.mp hx).1) (fun _ hx => (group_size hx).ge)
  have h₂ : ((batches t (cap t b)).card:ℝ) ≤ 12000*(cap t b:ℝ)^4 := by
    exact_mod_cast groups_count t (cap t b)
  have h₃ : (t:ℝ) ≤ 24*(cap t b:ℝ)^2*(gap t b:ℝ) := by exact_mod_cast hm.lo
  have ht₀ := log_natCast_nonneg t
  have h₄ := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 6
  have h₅ : 12000*24*(2:ℝ)^6 ≤ log t := by linarith only [hl.h₁]
  have h₆ := mul_le_mul_of_nonneg_right h₅ (pow_nonneg ht₀ (b*6))
  rw [pow_mul] at h₆
  have hp : 0 < log t := by linarith only [hl.h₁]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (t:ℝ)*((log t)^b)^6*log t)
  have h₇ := mul_le_mul_of_nonneg_right h₃ (by positivity :
    0 ≤ ((bad t b).card:ℝ)*(log t)^a*((log t)^b)^6*log t)
  change ((bad t b).card:ℝ)*(gap t b:ℝ)*(log t)^(a+b*6+1) ≤ _ at h₁
  rw [pow_succ,pow_add,pow_mul] at h₁
  have he : 12000*24*(cap t b:ℝ)^6 ≤ ((log t)^b)^6*log t := by linarith only [h₄,h₆]
  linarith only [h₇,mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)))
    (by positivity : 0 ≤ 24*(cap t b:ℝ)^2),mul_le_mul_of_nonneg_right he (sq_nonneg (t:ℝ))]
end
end Barycenter.RowsPrime

-- PrimeRowsProof
namespace Barycenter.RowsPrime
open Finset Real Filter Triple Weigh Weighted LocalFourth Combine Barycenter.Cube Rect
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {i j t a z w v b u R D E n m y q N k d r h e p : ℕ} {M Y S : Finset ℕ}

def Many (t m z : ℕ) :=
  ∃ Q : Finset ℕ, (t:ℝ) ≤ 2000000000*(log t)^4*(Q.card:ℝ) ∧
    ∀ q∈Q, ∃ r : ℕ, Pair m q ∧ Pair m r ∧ q ≠ r ∧ Mid m q ∧ q+r=z

lemma found (hm : Mesh t D h) (hl : 16*t ≤ m) (hu : m ≤ 20*t)
    (he : m∉thin t D h) (hy : Eligible m y) (hd : 0 < d) (hd' : d ≤ D) :
    ∃ z : ℕ, Nat.dist z y * D ≤ t ∧ z ≡ y [MOD 6*d] ∧ Many t m z := by
  obtain ⟨x,hx,hg⟩ := locate hm hl hu hy hd hd'
  have h₀ : m ∉ miss t x.1 (group h x) :=
    fun h => he (mem_biUnion.mpr ⟨x,hx,h⟩)
  have hv : ∃ z∈group h x, rich t x.1 m z := by
    by_contra! hh
    exact h₀ (mem_filter.mpr ⟨mem_range.mpr (by omega),fun z hz => ⟨(hg z hz).1,hh z hz⟩⟩)
  obtain ⟨z,hz,hv⟩ := hv
  obtain ⟨⟨hb,_⟩,h₁,h₂⟩ := hg z hz
  exact ⟨z,h₁,h₂,seats t x.1 m z,hv,fun q hq => ⟨z-q,seats_ok hb hq⟩⟩

theorem uniform_rows (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((bad t b).card:ℝ)*(log t)^a ≤ t ∧
    ∀ m : ℕ, 16*t ≤ m → m ≤ 20*t → m∉bad t b →
    ∀ y : ℕ, Eligible m y → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log t)^b →
      ∃ z : ℕ, (Nat.dist z y:ℝ)*(log t)^b ≤ t ∧ z ≡ y [MOD 6*d] ∧ Many t m z := by
  filter_upwards [good_mesh b,few_bad a b] with t hg hf
  refine ⟨hf,fun m hl hu he y hy d hd hd' => ?_⟩
  obtain ⟨z,hz,h₁,h₂⟩ := found hg.1 hl hu he hy hd (by exact_mod_cast hd'.trans hg.2.1)
  exact ⟨z,(mul_le_mul_of_nonneg_left hg.2.1 (Nat.cast_nonneg _)).trans (by exact_mod_cast hz),h₁,h₂⟩

def failed (t b : ℕ) :=
  (bad t b).image (fun m => m/2) ∪ (bad t b).image (fun m => m/2-1)

lemma both_bad (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((failed t b).card:ℝ)*(log t)^a ≤ t := by
  filter_upwards [few_bad (a+1) b,large_eventually] with t h hl
  have hh : (failed t b).card ≤ (bad t b).card+(bad t b).card :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  have hp : 0 < log t := by linarith only [hl.h₁]
  have hx : ((failed t b).card:ℝ) ≤ ((bad t b).card:ℝ)+(bad t b).card := by exact_mod_cast hh
  rw [pow_succ] at h
  linarith only [h,mul_le_mul_of_nonneg_right hx (pow_nonneg hp.le a),
    mul_le_mul_of_nonneg_left (show 2 ≤ log t by linarith only [hl.h₁])
      (by positivity : 0 ≤ ((bad t b).card:ℝ)*(log t)^a)]

theorem central_rows (a b : ℕ) :
    ∀ᶠ t : ℕ in atTop, ((failed t b).card:ℝ)*(log t)^a ≤ t ∧
    ∀ n : ℕ, 8*t ≤ n → n < 10*t → n∉failed t b →
    ∀ p : ℕ, Mid n p → ∀ e j : ℕ, e ≤ 1 → j ≤ 6 →
    let m := 2*n+2*e
    let y := 4*p+2*e+2*j-6
    (m%3=0 ∨ m%3=y%3) → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (log t)^b →
      ∃ z : ℕ, (Nat.dist z y:ℝ)*(log t)^b ≤ t ∧ z ≡ y [MOD 6*d] ∧ Many t m z := by
  filter_upwards [uniform_rows a b,both_bad a b,eventually_ge_atTop 16] with t h hf ht
  refine ⟨hf,?_⟩
  intro n hn hn' he p hp e j he' hj m y hc
  unfold Mid at hp
  have hx : m∉bad t b := by
    intro hx
    apply he
    rcases Nat.eq_zero_or_pos e with hz|hz
    · exact mem_union_left _ (mem_image.mpr ⟨m,hx,by unfold m;omega⟩)
    exact mem_union_right _ (mem_image.mpr ⟨m,hx,by unfold m;omega⟩)
  apply h.2 m (by unfold m;omega) (by unfold m;omega) hx y
  unfold Eligible Clean
  unfold m y at *
  exact ⟨by omega,by omega,by omega,by omega,hc⟩
end
end Barycenter.RowsPrime
#print axioms Barycenter.RowsPrime.near_mesh
#print axioms Barycenter.RowsPrime.miss_card
#print axioms Barycenter.RowsPrime.locate
#print axioms Barycenter.RowsPrime.few_bad
#print axioms Barycenter.RowsPrime.uniform_rows
#print axioms Barycenter.RowsPrime.both_bad
#print axioms Barycenter.RowsPrime.central_rows
