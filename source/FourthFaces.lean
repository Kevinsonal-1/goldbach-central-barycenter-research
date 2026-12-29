-- Pair of opposite faces, improving the fourth-form sieve to a fourth-power condition.
import FourthSieve

-- FaceClass
namespace Barycenter.Faces
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {L M d N R z H : ℕ} {P Q : ℕ → Prop} {i : Axis} {D : Vertex → ℕ}

lemma class_error (h : classAt P L) (hl : 0<L) (N : ℕ) {u : ℕ} (hu : P u) :
    |(∑ a∈range N,test (P a)) - (N:ℝ)/L| ≤ 1 := by
  simp_rw [h u hu]
  have hx (a : ℕ) : test (a ≡ u [MOD L]) = if a ≡ u [MOD L] then 1 else 0 := by
    by_cases h : a ≡ u [MOD L] <;> simp [test,h]
  simp_rw [hx]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card N hl u,Nat.cast_add]
  have h₁ : ((N/L:ℕ):ℝ) ≤ (N:ℝ)/L := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self N L
  have h₂ : (N:ℝ)/L ≤ ((N/L:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ (by positivity)]
    have hh := Nat.mod_add_div N L
    have hm := Nat.mod_lt N hl
    have hu' : N ≤ (N/L+1)*L := by rw [add_mul,one_mul,mul_comm (N/L)];omega
    exact_mod_cast hu'
  rw [abs_le]
  split <;> push_cast <;> constructor <;> linarith

lemma class_est (h : classAt P L) (hl : 0<L) (hs : 10*L ≤ N) :
    0 ≤ ∑ a∈range N,test (P a) ∧ ∑ a∈range N,test (P a) ≤ 11/10*((N:ℝ)/L) := by
  refine ⟨sum_nonneg fun a _ => by unfold test;split <;> norm_num,?_⟩
  by_cases he : ∃ u, P u
  · obtain ⟨u,hu⟩ := he
    have hh : (10:ℝ) ≤ (N:ℝ)/L := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hs
    linarith [(abs_le.mp (class_error h hl N hu)).2]
  push Not at he
  simp only [test,he,ite_false,sum_const_zero]
  positivity

lemma class_cancel (h : classAt P L) (hl : 0<L) (hd : 0<d) (hc : L.Coprime d) (N H n : ℕ) :
    |∑ a∈range N,test (P a)*residual d H (n+a)| ≤ 2 := by
  by_cases he : ∃ u, P u
  · obtain ⟨u,hu⟩ := he
    obtain ⟨r,hr⟩ := hit_residue H n d
    have hf := (Nat.chineseRemainder hc u r).property
    have hj : P (Nat.chineseRemainder hc u r) ∧
        n+(Nat.chineseRemainder hc u r).val ≡ H [MOD d] :=
      ⟨(h u hu _).mpr hf.1,(hf.2.add_left n).trans (hr.resolve_right hd.ne')⟩
    simp only [Cube.residual,hit,mul_sub,test_mul,sum_sub_distrib,← sum_mul]
    have h₁ := class_error (joint h d n H) (Nat.lcm_pos hl hd) N hj
    rw [hc.lcm_eq_mul,Nat.cast_mul,show (N:ℝ)/(L*(d:ℝ))=(N:ℝ)/L/d by field_simp] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (class_error h hl N hu) (by positivity : 0 ≤ 1/(d:ℝ))
    have h₃ : 1/(d:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul];exact_mod_cast hd
    rw [← abs_of_nonneg (by positivity : 0 ≤ 1/(d:ℝ)),← abs_mul,sub_mul] at h₂
    rw [abs_of_nonneg (by positivity : 0 ≤ 1/(d:ℝ)),one_mul] at h₂
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith [show (N:ℝ)/L/d=(N:ℝ)/L*(1/(d:ℝ)) by ring]
  push Not at he
  simp [test,he]

end
end Barycenter.Faces

-- FacePair
namespace Barycenter.Faces
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {L M d N R z H : ℕ} {P Q : ℕ → Prop} {i : Axis} {D : Vertex → ℕ}

lemma abs_res (h : classAt P L) (hl : 0<L) (hd : 0<d)
    (hs : 10*Nat.lcm L d ≤ N) (H n : ℕ) :
    |∑ a∈range N,test (P a)*Cube.residual d H (n+a)| ≤ 11/10*((N:ℝ)/Nat.lcm L d) := by
  have hu := Nat.lcm_pos hl hd
  have hv := Nat.le_of_dvd hu (Nat.dvd_lcm_left _ _)
  have hh := Nat.le_of_dvd (Nat.mul_pos hl hd) (Nat.lcm_dvd_mul L d)
  have hp := class_est h hl ((Nat.mul_le_mul_left _ hv).trans hs)
  have hq := class_est (joint h d n H) hu hs
  have h' : (N:ℝ)/L*(1/(d:ℝ)) ≤ (N:ℝ)/Nat.lcm L d := by
    rw [show (N:ℝ)/L*(1/(d:ℝ))=(N:ℝ)/(L*(d:ℝ)) by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hh)
  simp only [Cube.residual,hit,mul_sub,test_mul,sum_sub_distrib,← sum_mul]
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hp.2 (by positivity : 0 ≤ 1/(d:ℝ)),h',hq.1]
  linarith only [hq.2,mul_nonneg hp.1 (by positivity : 0 ≤ 1/(d:ℝ))]

lemma mul_count {X Y : ℝ} {s : ℕ} (hs : 0<s) (hl : 0<L) (hm : 0<M) (hz : 0<z)
    (ht : z*Nat.lcm L M ≤ s*L*M)
    (ha : |X| ≤ 11/10*((N:ℝ)/(s*(L:ℝ)))) (hb : |Y| ≤ 11/10*((N:ℝ)/M)) :
    |X*Y| ≤ 2*(N:ℝ)^2/(z*(Nat.lcm L M:ℝ)) := by
  rw [abs_mul]
  refine (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans ?_
  rw [show 11/10*((N:ℝ)/(s*(L:ℝ))) * (11/10*((N:ℝ)/M)) =
    (121/100*(N:ℝ)^2)/(s*(L:ℝ)*M) by field_simp;ring]
  have hu := Nat.lcm_pos hl hm
  exact div_le_div₀ (by positivity) (by gcongr;norm_num) (by positivity) (by exact_mod_cast ht)

lemma pair_count (h : classAt P L) (h' : classAt Q M)
    (hl : 0<L) (hm : 0<M) (hd : 0<d) (hz : 0<z)
    (hs : 10*z*Nat.lcm L d ≤ N) (hm' : 10*M ≤ N)
    (hcase : L.Coprime d ∨ z ≤ Nat.gcd (Nat.lcm L d) M) (H n : ℕ) :
    |(∑ a∈range N,test (P a)*Cube.residual d H (n+a)) * (∑ b∈range N,test (Q b))| ≤
    2*(N:ℝ)^2/(z*(Nat.lcm (Nat.lcm L d) M:ℝ)) := by
  have hu := Nat.lcm_pos hl hd
  have hv := class_est h' hm hm'
  have hw := hv.2
  rw [← abs_of_nonneg hv.1] at hw
  rcases hcase with hc|hg
  · refine mul_count hz hu hm hz ?_ ((class_cancel h hl hd hc N H n).trans ?_) hw
    · rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos hu hm) (Nat.lcm_dvd_mul _ _))
    have hh : 10 ≤ (N:ℝ)/(z*(Nat.lcm L d:ℝ)) := by
      rw [le_div_iff₀ (by positivity),← mul_assoc]
      exact_mod_cast hs
    linarith
  refine mul_count (by decide : 0 < 1) hu hm hz ?_ ?_ hw
  · rw [one_mul,← Nat.gcd_mul_lcm (Nat.lcm L d) M]
    exact Nat.mul_le_mul_right _ hg
  rw [Nat.cast_one,one_mul]
  exact abs_res h hl hd ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hz)).trans hs) H n

end
end Barycenter.Faces

-- FaceAxis
namespace Barycenter.Faces
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {L M d N R z H : ℕ} {P Q : ℕ → Prop} {i : Axis} {D : Vertex → ℕ}

def side (i : Axis) (b : Bool) : Finset Vertex := univ.filter fun v => v i=b
def cyc (D : Vertex → ℕ) (i : Axis) (b : Bool) := (side i b).lcm D

lemma mem_side {v : Vertex} {b : Bool} : v∈side i b ↔ v i=b := by simp [side]

lemma side_card (i : Axis) : (side i false).card=4 ∧ (side i true).card=4 := by
  have h₁ : (side i false).card = (side i true).card := by
    let f := fun (v : Vertex) (j : Axis) => !(v j)
    have hi : Function.Involutive f := by intro v;funext j;simp [f]
    have he : (side i false).image f = side i true := by
      ext v
      rw [mem_image,mem_side]
      constructor
      · rintro ⟨u,hh,rfl⟩
        simp [f,mem_side.mp hh]
      intro h
      exact ⟨f v,mem_side.mpr (by simp [f,h]),hi v⟩
    rw [← he,card_image_of_injective _ hi.injective]
  have h₂ := card_filter_add_card_filter_not (s:=univ) (fun v : Vertex => v i=false)
  simp only [card_univ,v_card,Bool.not_eq_false] at h₂
  unfold side at *
  omega

lemma cyc_dvd (D : Vertex → ℕ) (i : Axis) (b : Bool) :
    cyc D i b ∣ ∏ v∈side i b,D v := lcm_dvd fun _ hv => dvd_prod_of_mem _ hv

lemma cyc_pos (hd : ∀ v, 0 < D v) (i : Axis) (b : Bool) :
    0 < cyc D i b := Nat.pos_of_dvd_of_pos (cyc_dvd D i b) (prod_pos fun v _ => hd v)

lemma period_pair (D : Vertex → ℕ) (i : Axis) :
    Nat.lcm (cyc D i false) (cyc D i true) = period D := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (lcm_dvd fun v _ => dvd_lcm (mem_univ v))
      (lcm_dvd fun v _ => dvd_lcm (mem_univ v))
  apply Finset.lcm_dvd
  intro v _
  cases h : v i
  · exact (dvd_lcm (mem_side.mpr h)).trans (Nat.dvd_lcm_left _ _)
  exact (dvd_lcm (mem_side.mpr h)).trans (Nat.dvd_lcm_right _ _)

lemma cyc_iff (D : Vertex → ℕ) (i : Axis) (b : Bool) (a c : ℕ) :
    a ≡ c [MOD cyc D i b] ↔ ∀ v∈side i b, a ≡ c [MOD D v] := by
  rcases le_total a c with h|h
  · simp only [Nat.modEq_iff_dvd' h,cyc,Finset.lcm_dvd_iff]
  rw [Nat.ModEq.comm]
  simp_rw [Nat.modEq_iff_dvd' h]
  simp only [cyc,Finset.lcm_dvd_iff]
  exact forall_congr' fun v => forall_congr' fun _ =>
    (Nat.modEq_iff_dvd' (n:=D v) h).symm.trans Nat.ModEq.comm

lemma pick_axis (h₀ : (D base).Coprime d) (hz : rough d z) (hm : ∀ v, 0 < D v) (hd : 0 < d) :
    ∃ i : Axis, (cyc D i false).Coprime d ∨
      z ≤ Nat.gcd (Nat.lcm (cyc D i false) d) (cyc D i true) := by
  by_cases hc : (period D).Coprime d
  · refine ⟨0,Or.inl (hc.of_dvd_left ?_)⟩
    exact lcm_dvd fun v _ => dvd_lcm (mem_univ v)
  obtain ⟨p,hp,hh⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (period D) d ≠ 1 from hc)
  have hpd := hh.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨i,v,hi,hv⟩ := shared_axis hp h₀ (hh.trans (Nat.gcd_dvd_left _ _)) hpd
  refine ⟨i,Or.inr ((hz p hp hpd).trans (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ (Nat.lcm_pos (cyc_pos hm i false) hd)) ?_))⟩
  exact Nat.dvd_gcd (hpd.trans (Nat.dvd_lcm_right _ _)) (hv.trans (dvd_lcm (mem_side.mpr hi)))

end
end Barycenter.Faces

-- FaceSwap
namespace Barycenter.Faces
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {L M d N R z H : ℕ} {P Q : ℕ → Prop} {i : Axis} {D : Vertex → ℕ}

def put (x : Point) (i : Axis) (a b : ℕ) : Point := fun c =>
  if c.1=i then (if c.2 then b else a) else x c
def swap (i : Axis) (u : Point × PairNat) : Point × PairNat :=
  (put u.1 i u.2.1 u.2.2,readPair u.1 i)

lemma swap_inv (i : Axis) : Function.Involutive (swap i) := by
  rintro ⟨x,a,b⟩
  apply Prod.ext
  · funext c
    obtain ⟨j,h⟩ := c
    by_cases hj : j=i <;> cases h <;> simp [swap,put,readPair,hj]
  simp [swap,readPair,put]

lemma swap_eq (i : Axis) (N : ℕ) :
    (block N ×ˢ pairs N).image (swap i)=block N ×ˢ pairs N := by
  have h (u : Point × PairNat) (hu : u∈block N ×ˢ pairs N) : swap i u ∈ block N ×ˢ pairs N := by
    simp only [mem_product,block_mem,pairs,mem_range,swap,readPair] at hu ⊢
    refine ⟨fun c => ?_,hu.1 _,hu.1 _⟩
    unfold put
    split
    · split <;> first | exact hu.2.2 | exact hu.2.1
    exact hu.1 c
  ext u
  rw [mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact h v hv
  intro hu
  exact ⟨_,h _ hu,swap_inv i u⟩

lemma block_fiber (i : Axis) (N : ℕ) (f : Point → ℝ) :
    (∑ x∈block N, ∑ a∈range N,∑ b∈range N, f (put x i a b)) =
      (∑ x∈block N,f x)*(N:ℝ)^2 := by
  have he := congrArg (fun S : Finset (Point × PairNat) => ∑ p∈S,f p.1) (swap_eq i N)
  rw [sum_image (swap_inv i).injective.injOn,sum_product,sum_product] at he
  simp only [swap,pairs,sum_product,sum_const,nsmul_eq_mul,card_product,card_range,Nat.cast_mul,← mul_sum] at he
  exact he.trans (by ring)

lemma sum_est {f : Point → ℝ} (hn : 0<N) (i : Axis) (X : ℝ)
    (hh : ∀ x∈block N, |∑ a∈range N,∑ b∈range N, f (put x i a b)| ≤ X*(N:ℝ)^2) :
    |∑ x∈block N,f x| ≤ X*(N:ℝ)^6 := by
  have he := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hh)
  rw [block_fiber,abs_mul,abs_of_nonneg (sq_nonneg (N:ℝ)),sum_const,nsmul_eq_mul,block_count,Nat.cast_pow] at he
  exact le_of_mul_le_mul_right (he.trans_eq (by ring)) (by positivity : 0 < (N:ℝ)^2)

end
end Barycenter.Faces

-- FaceSplit
namespace Barycenter.Faces
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {L M d N R z H : ℕ} {P Q : ℕ → Prop} {i : Axis} {D : Vertex → ℕ}

def rest (x : Point) (i : Axis) (v : Vertex) := ∑ j∈univ.erase i,x (j,v j)
def matchSide (D : Vertex → ℕ) (x : Point) (i : Axis) (H : ℕ) (b : Bool) (a : ℕ) :=
  ∀ v∈side i b,rest x i v+a ≡ H [MOD D v]

lemma atV_put (x : Point) (i : Axis) (a b : ℕ) (v : Vertex) :
    atV (put x i a b) v = rest x i v + if v i then b else a := by
  rw [atV,← sum_erase_add _ _ (mem_univ i)]
  congr 1
  · apply sum_congr rfl
    intro j hj
    simp [put,(mem_erase.mp hj).1]
  simp [put]

lemma match_class (D : Vertex → ℕ) (x : Point) (i : Axis) (H : ℕ) (b : Bool) :
    classAt (matchSide D x i H b) (cyc D i b) := by
  intro a ha c
  rw [cyc_iff]
  exact ⟨fun h v hv => Nat.ModEq.add_left_cancel' _ ((h v hv).trans (ha v hv).symm),
    fun h v hv => ((h v hv).add_left _).trans (ha v hv)⟩

lemma at_pair (D : Vertex → ℕ) (x : Point) (i : Axis) (H a b : ℕ) :
    allHit D H (put x i a b) ↔ matchSide D x i H false a ∧ matchSide D x i H true b := by
  simp only [allHit,matchSide,atV_put,mem_side]
  constructor
  · intro h
    constructor <;> intro v hv <;> simpa [hv] using h v
  rintro ⟨h,h'⟩ v
  cases hv : v i
  · exact h v hv
  exact h' v hv

lemma at_pair_sum (D : Vertex → ℕ) (x : Point) (i : Axis) (d H N : ℕ) :
    (∑ a∈range N,∑ b∈range N,mixed D d H (put x i a b)) =
    (∑ a∈range N,test (matchSide D x i H false a)*Cube.residual d H (rest x i base + a)) *
    (∑ b∈range N,test (matchSide D x i H true b)) := by
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mixed,at_pair,← test_mul,atV_put,ite_eq_right (by simp [base] : ¬base i=true)]
  ring

end
end Barycenter.Faces

-- FaceMixed
namespace Barycenter.Faces
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {L M d N R z H : ℕ} {P Q : ℕ → Prop} {i : Axis} {D : Vertex → ℕ}

lemma cap_side (h : ∀ v,0<D v) (hd : 0<d) (hR : ∀ v,D v*(if v=base then d else 1) ≤ R)
    (i : Axis) : Nat.lcm (cyc D i false) d ≤ R^4 ∧ cyc D i true ≤ R^4 := by
  have he (b : Bool) :
      (∏ v∈side i b,D v*(if v=base then d else 1)) ≤ R^4 := by
    refine (prod_le_prod₀ (s:=side i b) (fun _ _ => Nat.zero_le _) (fun v _ => hR v)).trans_eq ?_
    have hc := side_card i
    rw [prod_const]
    cases b <;> simp [hc]
  constructor
  · have hh := he false
    rw [prod_mul_distrib,prod_ite_eq',ite_eq_left (show base∈side i false by rw [mem_side];rfl)] at hh
    have hu := Nat.le_of_dvd (prod_pos (s:=side i false) (fun v _ => h v)) (cyc_dvd D i false)
    exact (Nat.le_of_dvd (Nat.mul_pos (cyc_pos h i false) hd) (Nat.lcm_dvd_mul _ _)).trans
      ((Nat.mul_le_mul_right _ hu).trans hh)
  have hh := he true
  rw [prod_mul_distrib,prod_ite_eq',ite_eq_right (show base∉side i true by simp [mem_side,base]),mul_one] at hh
  exact (Nat.le_of_dvd (prod_pos (s:=side i true) (fun v _ => h v)) (cyc_dvd D i true)).trans hh

lemma split_bound (hd : 0 < d) (h : ∀ v, 0 < D v)
    (h₀ : (D base).Coprime d) (hz₀ : 0 < z) (hz : rough d z) (H : ℕ)
    (hR : ∀ v,D v*(if v=base then d else 1) ≤ R)
    (hs : 6000*z*R^4 ≤ N) :
    |∑ x∈block N, mixed D d H x| ≤ 2*(N:ℝ)^6/(z*(Nat.lcm (period D) d):ℝ) := by
  obtain ⟨i,hc⟩ := pick_axis h₀ hz h hd
  obtain ⟨hl,hm⟩ := cap_side h hd hR i
  have hu : 10*z*Nat.lcm (cyc D i false) d ≤ N :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 10 ≤ 6000)) hl).trans hs
  have hv : 10*cyc D i true ≤ N :=
    (Nat.mul_le_mul ((by decide : 10≤6000).trans (Nat.le_mul_of_pos_right _ hz₀)) hm).trans hs
  have hn := lt_of_lt_of_le (Nat.mul_pos (by decide) (cyc_pos h i true)) hv
  have he : Nat.lcm (Nat.lcm (cyc D i false) d) (cyc D i true) = Nat.lcm (period D) d := by
    rw [Nat.lcm_assoc,Nat.lcm_comm d,← Nat.lcm_assoc,period_pair]
  rw [show 2*(N:ℝ)^6/(z*(Nat.lcm (period D) d):ℝ) =
      (2/(z*(Nat.lcm (period D) d):ℝ))*(N:ℝ)^6 by ring]
  refine sum_est hn i _ (fun x _ => ?_)
  rw [at_pair_sum]
  have hh := pair_count (match_class D x i H false) (match_class D x i H true)
    (cyc_pos h i false) (cyc_pos h i true) hd hz₀ hu hv hc H (rest x i base)
  rw [he] at hh
  exact hh.trans_eq (by ring)

end
end Barycenter.Faces

-- FaceTotal
namespace Barycenter.Faces
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
variable {L M d N R z H : ℕ} {P Q : ℕ → Prop} {i : Axis} {D : Vertex → ℕ}

lemma prod_faces {N z : ℕ} {B : Vertex → ℕ}
    (hb : ∀ v, 0 < B v) (hz₀ : 0 < z) (H : ℕ)
    (A : Finset Vertex) (ha : base∉A) {D : Vertex → ℕ} (hd : ∀ v, 0 < D v)
    (hc : ∀ v, (B v).Coprime (D v)) (hz : rough (D base) z)
    (hR : ∀ v, B v*D v ≤ R) (hs : 6000*z*R^4 ≤ N) :
    |∑ x∈block N, prodWeight B D H A x| ≤
      2^(A.card+1)*(N:ℝ)^6/(z*(combined B D):ℝ) := by
  induction A using Finset.induction_on generalizing D with
  | empty =>
    simp_rw [split_base hc]
    have hl : Nat.lcm (period fun v => B v * drop D base v) (D base) = combined B D :=
      drop_period (hc base)
    have hh : (B base * drop D base base).Coprime (D base) := by simpa [drop] using hc base
    have hv (v : Vertex) : B v*drop D base v * (if v=base then D base else 1) ≤ R := by
      by_cases ht : v=base
      · subst v;simpa [drop] using hR base
      simpa [drop,ht] using hR v
    have he := split_bound (N:=N) (D:=fun v => B v * drop D base v) (hd base)
      (fun v => Nat.mul_pos (hb v) (positive_drop hd base v)) hh hz₀ hz H hv hs
    rw [hl] at he
    simpa using he
  | @insert v A hv ih =>
    have hvb : v ≠ base := fun h => ha (by rw [h]; simp)
    have ha' : base∉A := fun h => ha (mem_insert_of_mem h)
    have hp := positive_drop hd v
    have hc' (w : Vertex) : (B w).Coprime (drop D v w) := by
      by_cases hh : w=v
      · simp [drop,hh]
      simpa [drop,hh] using hc w
    have h₁ := combined_pos hb hd
    have h₂ := combined_pos hb hp
    have h₃ (w : Vertex) : B w * drop D v w ≤ R := by
      by_cases h : w=v
      · subst w
        simpa [drop] using (Nat.le_mul_of_pos_right _ (hd v)).trans (hR v)
      simpa [drop,h] using hR w
    have hh := Nat.le_of_dvd (Nat.mul_pos h₂ (hd v)) (drop_upper B D v)
    have hu := ih ha' hd hc hz hR
    have hw := ih ha' hp hc' (by simpa [drop,hvb.symm] using hz) h₃
    simp_rw [insert_split B D H hv hvb,sum_sub_distrib,← sum_div]
    rw [card_insert_of_notMem hv,pow_succ' _ (A.card+1),mul_assoc 2]
    exact combine_est (by exact_mod_cast hd v) (by exact_mod_cast hz₀) (by exact_mod_cast h₁)
      (by exact_mod_cast h₂) (by positivity) (by exact_mod_cast hh) hu hw


lemma assign_faces {S : Finset (Finset ℕ)} {R z N : ℕ} {B D : Finset ℕ → ℕ}
    (h : nice R z S B D) (hz : 0 < z) (hs : 6000*z*R^4 ≤ N)
    (H : ℕ) {A : Assignment} (ha : A ∈ domain S) :
    |∑ x∈block N, ∏ v : Vertex, hit (B (A v)) H (atV x v) * Cube.residual (D (A v)) H (atV x v)| ≤
      256*(N:ℝ)^6/(z*(modP (support A)):ℝ) := by
  let b := B ∘ A
  let d := D ∘ A
  have h₀ (v : Vertex) := h (A v) (dom_iff.mp ha v)
  have hb (v : Vertex) : 0 < b v := (h₀ v).2.2.1
  have hd (v : Vertex) : 0 < d v := (h₀ v).2.2.2.1
  have hc (v : Vertex) : (b v).Coprime (d v) := (h₀ v).2.2.2.2.1
  have he : combined b d = modP (support A) := by
    rw [← lcm_support A (fun v => all_pure (h₀ v).1)]
    exact congrArg period (funext fun v => (h₀ v).2.1)
  have hv := prod_faces hb hz H (univ.erase base) (by simp) hd hc (h₀ base).2.2.2.2.2.1
    (fun v => ((h₀ v).2.1.le.trans (h₀ v).2.2.2.2.2.2)) hs
  have hcard : (univ.erase base).card=7 := by rw [card_erase_of_mem (mem_univ _),card_univ,v_card]
  have hg (v : Vertex) : v=base ∨ v∈univ.erase base := by by_cases h : v=base <;> simp [h]
  rw [he,hcard,show (2:ℝ)^(7+1:ℕ)=256 by norm_num] at hv
  simpa only [prodWeight,hg,ite_true,b,d,Function.comp_apply] using hv


theorem sieve_faces {S : Finset (Finset ℕ)} {R z N : ℕ} {B D : Finset ℕ → ℕ}
    (h : nice R z S B D) (hz : 0 < z) (hR : 16 ≤ R) (hs : 6000*z*R^4 ≤ N)
    {c : Finset ℕ → ℝ} {C : ℝ} (hc : ∀ T∈S, |c T| ≤ C) (H : ℕ) :
    |cubeMass N (sieveFn S B D c H)| ≤
      C^8 * (256*(N:ℝ)^6/z) * (Real.exp 4352*(log R)^256) := by
  have h₀ : S ⊆ R.primesLE.powerset := fun T ht => (h T ht).1
  have he (A : Assignment) (ha : A ∈ domain S) :
      |(∏ v : Vertex,c (A v)) * ∑ x∈block N, ∏ v : Vertex,
        hit (B (A v)) H (atV x v) * Cube.residual (D (A v)) H (atV x v)| ≤
        C^8 * (256*(N:ℝ)^6/z) * (1/(modP (support A):ℝ)) := by
    have hv : |∏ v : Vertex,c (A v)| ≤ C^8 := by
      rw [Finset.abs_prod]
      have he := prod_le_prod₀ (s:=univ) (fun _ _ => abs_nonneg _)
        (fun v _ => hc (A v) (dom_iff.mp ha v))
      rwa [prod_const,card_univ,v_card] at he
    rw [abs_mul]
    refine (mul_le_mul hv (assign_faces h hz hs H ha) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  rw [mass_expansion]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (harmonic_bound hR h₀) (by positivity)


theorem weighted_faces {N R z : ℕ} {A B C : ℕ → ℕ → ℝ} {X Y Z : ℝ}
    (ha : uniform N A X) (hb : uniform N B Y) (hc : uniform N C Z)
    {S : Finset (Finset ℕ)} {b d : Finset ℕ → ℕ} (h : nice R z S b d)
    (hz : 0 < z) (hR : 16 ≤ R) (hs : 6000*z*R^4 ≤ N)
    {c : Finset ℕ → ℝ} {L : ℝ} (hl : ∀ T∈S, |c T| ≤ L) (H : ℕ) :
    corr N A B C (sieveFn S b d c H) ^ 8 ≤
      (N:ℝ)^24*(X*Y*Z*L)^8*(256*Real.exp 4352)*(log R)^256/z := by
  refine (box_bound ha hb hc _).trans ?_
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (sieve_faces h hz hR hs hl H))
    (by positivity)).trans_eq (by ring)


theorem total_faces {N R z : ℕ} {A B C : ℕ → ℕ → ℝ} {X Y Z : ℝ}
    (ha : uniform N A X) (hb : uniform N B Y) (hc : uniform N C Z)
    {S : Finset (Finset ℕ)} {b d : Finset ℕ → ℕ} (h : nice R z S b d)
    (hz : 0 < z) (hR : 16 ≤ R) (hs : 6000*z*R^4 ≤ N) (H : ℕ) :
    (∑ T∈S, |discrepancy N A B C H (b T) (d T)|) ^ 8 ≤
      (N:ℝ)^24*(X*Y*Z)^8*(256*Real.exp 4352)*(log R)^256/z := by
  let c := fun T => if 0 ≤ discrepancy N A B C H (b T) (d T) then (1:ℝ) else -1
  have hl (T : Finset ℕ) (_ : T∈S) : |c T| ≤ 1 := by unfold c; split <;> simp
  have he (T : Finset ℕ) : c T * discrepancy N A B C H (b T) (d T) =
      |discrepancy N A B C H (b T) (d T)| := by
    unfold c
    split
    next h => rw [one_mul,abs_of_nonneg h]
    next h => rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]
  have ht := weighted_faces ha hb hc h hz hR hs hl H
  simpa only [corr_linear,he,mul_one] using ht

end
end Barycenter.Faces

-- FaceShort
namespace Barycenter.Faces
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
open Weigh
variable {N H : ℕ} {J : Plane N H} {X Y Z : ℝ}
variable {P : SetN} {z R k E : ℕ}
lemma short_faces (h : medium P z R) (hz : 0 < z) (hr : 16 ≤ R)
    (hzr : z ≤ R) (he : z^k*E ≤ R) (hs : 6000*z*R^4 ≤ N) (hb : Bound J X Y Z) :
    (∑ U∈trials E P,∑ T∈light z k,delta J U T)^8 ≤
      (N:ℝ)^24*(X*Y*Z)^8*(256*Real.exp 4352)*(log R)^256/z := by
  have ht := total_faces hb.ha hb.hb hb.hc (h.nice hzr he) hz hr hs H
  rw [packed,sum_image h.inj] at ht
  have heq : (∑ U∈trials E P,∑ T∈light z k,delta J U T) =
      ∑ x∈tuples P E z k,|Barycenter.Cube.discrepancy N J.A J.B J.C H
        (splitSmall z (join x)) (splitBig z (join x))| := by
    rw [← sum_product']
    apply sum_congr rfl
    intro x hx
    obtain ⟨hu,ht⟩ := mem_product.mp hx
    unfold splitSmall splitBig delta
    rw [(h.recover hx).1,(h.recover hx).2,J.diff (h.info hu).1 (all_pure (mem_filter.mp ht).1)]
  rwa [heq]


end
end Barycenter.Faces
#print axioms Barycenter.Faces.class_cancel
#print axioms Barycenter.Faces.pair_count
#print axioms Barycenter.Faces.pick_axis
#print axioms Barycenter.Faces.sum_est
#print axioms Barycenter.Faces.at_pair_sum
#print axioms Barycenter.Faces.split_bound
#print axioms Barycenter.Faces.prod_faces
#print axioms Barycenter.Faces.total_faces
#print axioms Barycenter.Faces.short_faces
