-- A cubic modulus range for a centered sifted function via four-cell harmonic estimates.
-- Partial result. Compile FourthPath and FourthSieve first.
import FourthPath
import FourthSieve

-- CrossSpin
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {R H : ℕ} {V : ℝ}
abbrev Spectrum := Vertex → PairNat

lemma corners {M : Type} [CommMonoid M] (F : Vertex → M) :
    ∏ v : Vertex,F v =
    ((F (vertices false false false) * F (vertices true false false)) *
      (F (vertices false true false) * F (vertices true true false))) *
    ((F (vertices false false true) * F (vertices true false true)) *
      (F (vertices false true true) * F (vertices true true true))) := by
  let g := fun u : Bool × Bool × Bool => vertices u.1 u.2.1 u.2.2
  let r := fun v : Vertex => (v 0,v 1,v 2)
  have hh : ∏ v : Vertex,F v = ∏ u : Bool × Bool × Bool, F (g u) := by
    apply prod_bij' (fun v _ => r v) (fun u _ => g u) (by simp) (by simp)
    · intro v _
      funext i
      fin_cases i <;> rfl
    · exact fun _ _ => rfl
    intro v _
    have he : g (r v)=v := by funext i; fin_cases i <;> rfl
    rw [he]
  rw [hh]
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,g]
  ac_rfl


def spin (c : Coord) : Vertex ≃ Vertex where
  toFun v j := if j=c.1 then xor (v 2) c.2 else v (Equiv.swap c.1 2 j)
  invFun v j := if j=2 then xor (v c.1) c.2 else v (Equiv.swap c.1 2 j)
  left_inv := by
    intro v;funext j
    by_cases h : j=2
    · subst j;cases c.2 <;> simp
    have ht : Equiv.swap c.1 (2:Axis) j ≠ c.1 := by
      intro hj
      apply h
      exact (Equiv.swap c.1 (2:Axis)).injective (hj.trans (by simp))
    simp [h,ht]
  right_inv := by
    intro v;funext j
    by_cases h : j=c.1
    · subst j;cases c.2 <;> simp
    have ht : Equiv.swap c.1 (2:Axis) j ≠ 2 := by
      intro hj
      apply h
      exact (Equiv.swap c.1 (2:Axis)).injective (hj.trans (by simp))
    simp [h,ht]
def cross (c : Coord) := Equiv.swap c.1 (2:Axis) 1
lemma cross_ne (c : Coord) : cross c ≠ c.1 := by
  intro h
  have hh : (1:Axis)=2 := (Equiv.swap c.1 (2:Axis)).injective (h.trans (by simp))
  exact (by decide : (1:Axis) ≠ 2) hh

def face (A : Spectrum) (c : Coord) :=
  ∏ v : Vertex,if v c.1=c.2 then phase (A v) else 1
def center (A : Spectrum) (b : Bool) (d : Bool) :=
  phase (A (vertices false b d))*phase (A (vertices true b d))
lemma face_spin (A : Spectrum) (c : Coord) :
    face A c = center (A ∘ spin c) false false * center (A ∘ spin c) true false := by
  rw [face,← Equiv.prod_comp (spin c),corners]
  cases hc : c.2 <;> simp [spin,center,vertices,hc]

lemma side_spin (A : Spectrum) (c : Coord) (b : Bool) :
    face A (cross c,b) = center (A ∘ spin c) b false * center (A ∘ spin c) b true := by
  have ht : Equiv.swap c.1 (2:Axis) (cross c) = 1 := by simp [cross]
  rw [face,← Equiv.prod_comp (spin c),corners]
  cases b <;> simp [spin,center,vertices,cross_ne c,ht]

end
end Barycenter.Frequencies

-- CrossPack
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {R H : ℕ} {V : ℝ}

abbrev Cell := PairNat × PairNat
abbrev Quad := Cell × Cell × Cell × Cell
def octet (R : ℕ) : Finset Spectrum := Fintype.piFinset fun _ => pool R
def cellBox (R : ℕ) := pool R ×ˢ pool R
def fourBox (R : ℕ) := cellBox R ×ˢ cellBox R ×ˢ cellBox R ×ˢ cellBox R
def twoSpots (A : Spectrum) (b d : Bool) : Cell :=
  (A (vertices false b d),A (vertices true b d))
def pack4 (A : Spectrum) : Quad :=
  (twoSpots A false false,twoSpots A true false,twoSpots A false true,twoSpots A true true)
def packSpin (c : Coord) (A : Spectrum) := pack4 (A ∘ spin c)
def cellWt (u : Cell) := wt u.1 * wt u.2
def cellVal (u : Cell) := phase u.1 * phase u.2
def quadWt (x : Quad) :=
  (cellWt x.1*cellWt x.2.1)*(cellWt x.2.2.1*cellWt x.2.2.2)
def spectrumWt (A : Spectrum) := ∏ v,wt (A v)
def target (N : ℕ) (x : Quad) := quadWt x *
  (mainEdge N (cellVal x.1*cellVal x.2.1) *
    (‖kernel N (cellVal x.1*cellVal x.2.2.1)‖ * ‖kernel N (cellVal x.2.1*cellVal x.2.2.2)‖))
def active (N : ℕ) (c : Coord) (A : Spectrum) := mainEdge N (face A c) *
  (‖kernel N (face A (cross c,false))‖*‖kernel N (face A (cross c,true))‖)

lemma octet_mem {A : Spectrum} : A∈octet R ↔ ∀ v,A v∈pool R := Fintype.mem_piFinset

lemma pack_inj (c : Coord) : Function.Injective (packSpin c) := by
  intro A B h
  unfold packSpin at h
  have he : A ∘ spin c = B ∘ spin c := by
    generalize A ∘ spin c = X, B ∘ spin c = Y at *
    funext v
    have hv : vertices (v 0) (v 1) (v 2)=v := by funext i;fin_cases i <;> rfl
    rw [← hv]
    simp only [pack4,twoSpots,Prod.mk.injEq] at h
    cases (v 0) <;> cases (v 1) <;> cases (v 2) <;> tauto
  funext v
  obtain ⟨u,rfl⟩ := (spin c).surjective v
  exact congrFun he u

lemma pack_subset (c : Coord) (R : ℕ) : (octet R).image (packSpin c) ⊆ fourBox R := by
  intro u hu
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hu
  have hh := octet_mem.mp hA
  simp [packSpin,fourBox,cellBox,pack4,twoSpots,hh]

lemma packed (c : Coord) (A : Spectrum) (N : ℕ) :
    spectrumWt A * active N c A = target N (packSpin c A) := by
  rw [active,face_spin,side_spin,side_spin,spectrumWt,← Equiv.prod_comp (spin c),corners]
  rfl

lemma target_pos (N : ℕ) (x : Quad) : 0 ≤ target N x := by
  have hh (u : Cell) : 0 ≤ cellWt u := mul_nonneg (wt_pos _) (wt_pos _)
  exact mul_nonneg (mul_nonneg (mul_nonneg (hh _) (hh _)) (mul_nonneg (hh _) (hh _)))
    (mul_nonneg (pos_main _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

lemma pack_est (c : Coord) (N R : ℕ) :
    ∑ A∈octet R,spectrumWt A * active N c A ≤ ∑ x∈fourBox R,target N x := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (pack_subset c R) (fun i _ _ => target_pos _ i))
  rw [sum_image (pack_inj c).injOn]
  exact le_of_eq (sum_congr rfl fun A _ => packed c A N)

end
end Barycenter.Frequencies

-- CrossEdge
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {R H : ℕ} {V : ℝ}

lemma grouped_cell (f : ℂ → ℝ) :
    grouped R f = ∑ u∈cellBox R,cellWt u * f (cellVal u) := by
  rw [cellBox,sum_product]
  rfl

lemma chain_eq (R N : ℕ) : ∑ x∈fourBox R,target N x = chain N R := by
  unfold chain twig
  simp only [fourBox,sum_product,grouped_cell]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul_sum]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold target quadWt
  dsimp only
  ring

lemma active_est (N : ℕ) (hr : 1 ≤ R) (hV : FewDiv R V) (hv : 0≤V) (c : Coord) :
    ∑ A∈octet R,spectrumWt A * active N c A ≤ V^4*chainCost (R^2) N := by
  refine (pack_est c N R).trans ?_
  rw [chain_eq]
  exact chain_limit N hr hV hv
end
end Barycenter.Frequencies

-- CrossProfile
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {R H : ℕ} {V : ℝ}

variable {M : ℕ}
def profile (N : ℕ) (A : Spectrum) := ∏ c : Coord,kernel N (face A c)

lemma face_unit (A : Spectrum) (c : Coord) : ‖face A c‖=1 := by
  rw [face,norm_prod]
  refine prod_eq_one fun _ _ => ?_
  split <;> first | exact phase_unit _ | exact norm_one

lemma active_pos (N : ℕ) (c : Coord) (A : Spectrum) : 0 ≤ active N c A :=
  mul_nonneg (pos_main _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

lemma profile_point (N : ℕ) (A : Spectrum) (c : Coord) (hc : face A c ≠ 1) :
    ‖profile N A‖ ≤ active N c A := by
  let u : Coord := (cross c,false)
  let v : Coord := (cross c,true)
  have hu : u≠c := fun he => cross_ne c (congrArg Prod.fst he)
  have hv : v≠c := fun he => cross_ne c (congrArg Prod.fst he)
  have huv : u≠v := by simp [u,v]
  have hd : Disjoint {c,u,v} (univ \ ({c,u,v} : Finset Coord)) := disjoint_sdiff
  rw [profile,norm_prod,← union_sdiff_of_subset (subset_univ ({c,u,v} : Finset Coord)),prod_union hd]
  refine (mul_le_of_le_one_right (prod_nonneg fun _ _ => norm_nonneg _) ((prod_le_prod₀
    (fun _ _ => norm_nonneg _) (fun j _ => kernel_unit (face_unit A j) N)).trans_eq
      (prod_const_one))).trans_eq ?_
  rw [prod_insert (by simp [hu.symm,hv.symm]),prod_insert (by simp [huv]),prod_singleton,
    active,mainEdge,ite_eq_right hc]

lemma profile_gap (hn : 0<N) (hm : 0<M) (A : Spectrum) (hh : ∀ c, (face A c)^M=1) :
    ‖profile N A - profile M A‖ ≤ ∑ c : Coord,active N c A := by
  by_cases he : ∀ c,face A c = 1
  · simp only [profile,he,kernel_one hn,kernel_one hm,sub_self,norm_zero]
    exact sum_nonneg fun _ _ => active_pos _ _ _
  push Not at he
  obtain ⟨c,hc⟩ := he
  have h₀ : profile M A = 0 :=
    prod_eq_zero (mem_univ c) (kernel_null hc (hh c))
  rw [h₀,sub_zero]
  exact (profile_point N A c hc).trans
    (single_le_sum (f:=fun d => active N d A) (fun _ _ => active_pos _ _ _) (mem_univ c))

lemma spectrum_pos (A : Spectrum) : 0 ≤ spectrumWt A := prod_nonneg fun _ _ => wt_pos _

lemma profile_sum (hn : 0<N) (hm : 0<M) (hr : 1 ≤ R) (hV : FewDiv R V) (hv : 0≤V)
    (hh : ∀ A∈octet R,∀ c, (face A c)^M=1) :
    ∑ A∈octet R,spectrumWt A * ‖profile N A - profile M A‖ ≤ 6*(V^4*chainCost (R^2) N) := by
  have hs := sum_le_sum fun A h => mul_le_mul_of_nonneg_left
    (profile_gap hn hm A (hh A h)) (spectrum_pos A)
  simp only [mul_sum] at hs
  rw [sum_comm (s:=octet R) (t:=univ)] at hs
  refine hs.trans ((sum_le_sum fun c _ => active_est N hr hV hv c).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,show Fintype.card Coord=6 by simp [Coord,Axis]]
  norm_num
end
end Barycenter.Frequencies

-- CrossExpand
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {R H : ℕ} {V : ℝ}

def spectral (R : ℕ) (u : PairNat → ℂ) (n : ℕ) := ∑ x∈pool R,u x * (phase x)^n
def coeff (u : PairNat → ℂ) (A : Spectrum) := ∏ v,u (A v)
def avgCube (N : ℕ) (f : ℕ → ℂ) := (∑ x∈block N,∏ v, f (atV x v))/(N:ℂ)^6

lemma corner_pow (z : ℂ) (x : Point) (v : Vertex) :
    z^(atV x v) = ∏ c : Coord,(if v c.1=c.2 then z else 1)^x c := by
  rw [atV,← prod_pow_eq_pow_sum,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  rw [Fintype.prod_bool]
  cases v i <;> simp

lemma cube_pow (x : Point) (A : Spectrum) :
    ∏ v,phase (A v)^(atV x v) = ∏ c : Coord,(face A c)^(x c) := by
  simp_rw [corner_pow]
  rw [Finset.prod_comm]
  simp only [face,prod_pow]

lemma cube_sum (N : ℕ) (A : Spectrum) :
    (∑ x∈block N,∏ v,phase (A v)^(atV x v))/(N:ℂ)^6 = profile N A := by
  simp_rw [cube_pow,profile,kernel,prod_div_distrib,prod_const,card_univ,
    show Fintype.card Coord=6 by simp [Coord,Axis]]
  rw [prod_univ_sum]
  rfl

lemma avg_expansion (N R : ℕ) (u : PairNat → ℂ) :
    avgCube N (spectral R u) = ∑ A∈octet R,coeff u A*profile N A := by
  unfold avgCube spectral
  simp_rw [prod_univ_sum,prod_mul_distrib]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun A _ => ?_
  rw [← mul_sum,mul_div_assoc,cube_sum]
  rfl

lemma phase_period {M : ℕ} (hx : 0 < x.1) (h : x.1 ∣ M) : phase x ^ M = 1 := by
  rw [phase,← e_nsmul,← mul_div_assoc,mul_comm, mul_div_assoc,
    ← Nat.cast_div h (by positivity : (x.1:ℝ)≠0),← Nat.cast_mul,e_natCast]

lemma face_period {M : ℕ} (hM : ∀ d,1 ≤ d → d ≤ R → d ∣ M)
    (A : Spectrum) (hA : A∈octet R) (c : Coord) :
    (face A c)^M=1 := by
  rw [face,← prod_pow]
  refine prod_eq_one fun v _ => ?_
  obtain ⟨ha,hb,_⟩ := in_pool.mp (octet_mem.mp hA v)
  split
  · exact phase_period ha (hM _ ha hb)
  rw [one_pow]

lemma bound_avg {u : PairNat → ℂ} {M : ℕ} {C : ℝ} (_hc : 0 ≤ C)
    (hu : ∀ p∈pool R,‖u p‖ ≤ C*wt p) (hn : 0<N) (hm : 0<M) (hr : 1 ≤ R)
    (hV : FewDiv R V) (hv : 0≤V) (hM : ∀ d,1 ≤ d → d ≤ R → d ∣ M) :
    ‖avgCube N (spectral R u) - avgCube M (spectral R u)‖ ≤
      C^8*(6*(V^4*chainCost (R^2) N)) := by
  rw [avg_expansion,avg_expansion,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (profile_sum hn hm hr hV hv (face_period hM)) (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun A hA => ?_
  rw [← mul_sub,norm_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [coeff,norm_prod]
  have hh := prod_le_prod₀ (s:=univ) (fun _ _ => norm_nonneg _)
    (fun v _ => hu _ (octet_mem.mp hA v))
  rwa [prod_mul_distrib,prod_const,card_univ,v_card] at hh

end
end Barycenter.Frequencies

-- CrossTone
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {R H : ℕ} {V : ℝ}

lemma primitive_phase (hd : 0 < d) : IsPrimitiveRoot (phase (d,1)) d := by
  convert Complex.isPrimitiveRoot_exp d hd.ne' using 1
  simp only [phase,e,Nat.cast_one,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
  congr 1
  ring

lemma basic_phase (d a : ℕ) : phase (d,1)^a = phase (d,a) := by
  simp only [phase,← e_nsmul,Nat.cast_one,← mul_div_assoc,mul_one]

def tone (d H n a : ℕ) := (phase (d,a)^H)⁻¹ * phase (d,a)^n

lemma ortho (hd : 0 < d) (H n : ℕ) :
    ∑ a∈range d,tone d H n a = d * (hit d H n : ℂ) := by
  let u := phase (d,1)
  have hu : IsPrimitiveRoot u d := primitive_phase hd
  have hun : u≠0 := hu.ne_zero hd.ne'
  have ht (a : ℕ) : tone d H n a = ((u^H)⁻¹ * u^n)^a := by
    rw [tone,← basic_phase d a, mul_pow,inv_pow,pow_right_comm u H,pow_right_comm u n]
  have he : u^H=u^n ↔ n ≡ H [MOD d] := by
    rw [eq_comm,(hu.isOfFinOrder hd.ne').pow_eq_pow_iff_modEq,← hu.eq_orderOf]
  simp_rw [ht]
  by_cases hm : n ≡ H [MOD d]
  · rw [he.mpr hm,inv_mul_cancel₀ (pow_ne_zero _ hun)]
    simp [hit,test,hm]
  have hx : (u^H)⁻¹*u^n ≠ 1 := by
    intro h
    have heq := (inv_mul_eq_one₀ (pow_ne_zero H hun)).mp h
    exact hm (he.mp heq)
  rw [geom_sum_eq hx,mul_pow,inv_pow,pow_right_comm u H,pow_right_comm u n,hu.pow_eq_one]
  simp [hit,test,hm]
end
end Barycenter.Frequencies

-- CrossLift
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {R H : ℕ} {V : ℝ}

variable {b : ℕ}

lemma tone_lift (hd : 0<d) (b H n i : ℕ) :
    tone (b*d) H n (i*d) = tone b H n i := by
  have hp : phase (b*d,i*d)=phase (b,i) := by
    simp only [phase,Nat.cast_mul]
    rw [mul_div_mul_right _ _ (by positivity : (d:ℝ)≠0)]
  rw [tone,tone,hp]

lemma tone_cut (hd : 0<d) (b H n : ℕ) :
    ∑ a∈range (b*d), (if d∣a then tone (b*d) H n a else 0) = ∑ i∈range b, tone b H n i := by
  rw [← sum_filter]
  have he : (range (b*d)).filter (fun a => d∣a) = (range b).image (fun i => i*d) := by
    ext a
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨ha,i,rfl⟩
      rw [mul_comm d] at ha ⊢
      exact ⟨i,(Nat.mul_lt_mul_right hd).mp ha,rfl⟩
    rintro ⟨i,hi,rfl⟩
    exact ⟨(Nat.mul_lt_mul_right hd).mpr hi,dvd_mul_left _ _⟩
  rw [he,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hd h)]
  exact sum_congr rfl fun i _ => tone_lift hd b H n i

def sliceCoeff (m d H a : ℕ) : ℂ :=
  if d∣a then 0 else (phase (m,a)^H)⁻¹/(m:ℂ)

lemma slice_expand (hb : 0<b) (hd : 0<d) (hc : b.Coprime d) (H n : ℕ) :
    ∑ a∈range (b*d),sliceCoeff (b*d) d H a * phase (b*d,a)^n =
      ((hit b H n * residual d H n : ℝ) : ℂ) := by
  have h (a : ℕ) : sliceCoeff (b*d) d H a * phase (b*d,a)^n =
      (tone (b*d) H n a - (if d∣a then tone (b*d) H n a else 0))/((b*d:ℕ):ℂ) := by
    unfold sliceCoeff
    split
    · simp
    rw [sub_zero,div_mul_eq_mul_div,tone]
  simp_rw [h]
  rw [← sum_div,sum_sub_distrib,tone_cut hd,ortho (Nat.mul_pos hb hd),ortho hb,
    Cube.residual,mul_sub,hit_joint hc]
  push_cast
  have hdb : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hdd : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp

lemma slice_bound (m d H a : ℕ) : ‖sliceCoeff m d H a‖ ≤ 1/(m:ℝ) := by
  unfold sliceCoeff
  split
  · rw [norm_zero];positivity
  rw [norm_div,norm_inv,norm_pow,phase_unit,one_pow,inv_one,Complex.norm_natCast]
end
end Barycenter.Frequencies

-- CrossSeries
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {R H : ℕ} {V : ℝ}

lemma pool_sumC (f : PairNat → ℂ) (Q : ℕ) :
    ∑ x∈pool Q,f x = ∑ d∈Icc 1 Q, ∑ a∈range d, f (d,a) := by
  rw [pool,sum_filter,sum_product]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter]
  have hh : (range Q).filter (fun a => a < d)=range d := by
    ext a
    have h := (mem_Icc.mp hd).2
    simp only [mem_filter,mem_range]
    omega
  rw [hh]


variable {S : Finset (Finset ℕ)} {B D : Finset ℕ → ℕ} {c : Finset ℕ → ℝ} {C : ℝ} {z : ℕ}

def harmonics (S : Finset (Finset ℕ)) (D : Finset ℕ → ℕ) (c : Finset ℕ → ℝ) (H : ℕ)
    (x : PairNat) : ℂ :=
  if x.1 ∈ S.image modP then
    c x.1.primeFactors * sliceCoeff x.1 (D x.1.primeFactors) H x.2
  else 0

lemma harmonics_bound (h : nice R z S B D) (hC : 0 ≤ C) (hc : ∀ T∈S, |c T| ≤ C)
    (H : ℕ) (x : PairNat) : ‖harmonics S D c H x‖ ≤ C*wt x := by
  rw [harmonics]
  split
  · rename_i hh
    obtain ⟨T,ht,he⟩ := mem_image.mp hh
    rw [← he,factors (all_pure (h T ht).1),norm_mul,Complex.norm_real,Real.norm_eq_abs,wt,← he]
    exact mul_le_mul (hc T ht) (slice_bound ..) (norm_nonneg _) hC
  rw [norm_zero]
  exact mul_nonneg hC (wt_pos _)

lemma harmonics_expand (h : nice R z S B D) (c : Finset ℕ → ℝ) (H n : ℕ) :
    spectral R (harmonics S D c H) n = (sieveFn S B D c H n:ℂ) := by
  have hf (T : Finset ℕ) (ht : T ∈ S) := factors (all_pure (h T ht).1)
  have hi : Set.InjOn modP S := by
    intro T ht U hu he
    exact (hf _ ht).symm.trans ((congrArg Nat.primeFactors he).trans (hf _ hu))
  have hs : S.image modP ⊆ Icc 1 R := by
    intro m hm
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr ⟨mod_pos (all_pure (h T ht).1),(h T ht).2.2.2.2.2.2⟩
  rw [spectral,pool_sumC,← sum_subset hs (by
    intro d _ hd
    simp [harmonics,hd]),sum_image hi,sieveFn,Complex.ofReal_sum]
  refine sum_congr rfl fun T ht => ?_
  obtain ⟨_,he,hb,hd,hc,_,_⟩ := h T ht
  simp only [harmonics,ite_eq_left (mem_image_of_mem modP ht),hf T ht,mul_assoc,← mul_sum]
  rw [← he,slice_expand hb hd hc]
  push_cast
  rfl
end
end Barycenter.Frequencies

-- CrossSupport
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {R H : ℕ} {V : ℝ}

variable {S : Finset (Finset ℕ)} {B D : Finset ℕ → ℕ} {c : Finset ℕ → ℝ} {z : ℕ}

lemma red_large (hx : x∈pool R) (hd : d ∣ x.1) (hr : rough d z)
    (ha : ¬d∣x.2) : z ≤ red x := by
  have hd' : d ∣ fact x * red x := by rw [factor];exact hd
  have hne : Nat.gcd d (red x) ≠ 1 := by
    intro h
    have hc : d.Coprime (red x) := h
    exact ha (dvd_trans (hc.dvd_of_dvd_mul_right hd') (Nat.gcd_dvd_right ..))
  obtain ⟨p,hp,hq⟩ := Nat.exists_prime_and_dvd hne
  exact (hr p hp (dvd_trans hq (Nat.gcd_dvd_left ..))).trans
    (Nat.le_of_dvd (red_pos hx) (dvd_trans hq (Nat.gcd_dvd_right ..)))

lemma harmonics_red (h : nice R z S B D) (hx : x∈pool R)
    (hu : harmonics S D c H x ≠ 0) : z ≤ red x := by
  rw [harmonics] at hu
  split at hu
  · rename_i hh
    obtain ⟨T,ht,he⟩ := mem_image.mp hh
    obtain ⟨hp,hm,_,_,_,hr,_⟩ := h T ht
    rw [← he,factors (all_pure hp)] at hu
    refine red_large hx (by rw [← he,← hm];exact dvd_mul_left _ _) hr ?_
    intro ha
    exact hu (by simp only [sliceCoeff,ite_eq_left ha,mul_zero])
  exact False.elim (hu rfl)
end
end Barycenter.Frequencies

-- CrossCompact
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {R H : ℕ} {V : ℝ}

lemma crude16 {x z : ℕ} (hx : 16 ≤ x) (hz : z ≤ x) :
    ∑ l∈z.primesLE, (1:ℝ)/l ≤ log (log x) + 16 := by
  let A := z.primesLE.filter fun i => 16 < i
  let B := z.primesLE.filter fun i => ¬ 16 < i
  have ht := Sifting.mertens_upper A hx (fun i hi => (Nat.mem_primesLE.mp (mem_filter.mp hi).1).2)
    (fun _ hi => (mem_filter.mp hi).2) (fun _ hi => (Nat.mem_primesLE.mp (mem_filter.mp hi).1).1.trans hz)
  have hs : B ⊆ Icc 2 16 := by
    intro i hi
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp (mem_filter.mp hi).1).2.two_le,le_of_not_gt (mem_filter.mp hi).2⟩
  have hb : ∑ l∈B,(1:ℝ)/l ≤ 15 := by
    refine (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans ?_
    · intro i hi
      exact div_le_self (by norm_num) (by exact_mod_cast ((show 1 ≤ (2:ℕ) by decide).trans (mem_Icc.mp (hs hi)).1))
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast ((card_le_card hs).trans (by decide : (Icc 2 16 : Finset ℕ).card ≤ 15))
  rw [← sum_filter_add_sum_filter_not z.primesLE (fun i => 16 < i)]
  change ∑ l∈A,(1:ℝ)/l + ∑ l∈B,(1:ℝ)/l ≤ _
  linarith

lemma harmonic16 {R : ℕ} {S : Finset (Finset ℕ)} (hR : 16 ≤ R) (hs : S ⊆ R.primesLE.powerset) :
    ∑ A∈domain S,1/(modP (support A):ℝ) ≤ Real.exp 4096*(log R)^256 := by
  refine (Cube.grouped hs).trans ?_
  have hh := crude16 hR le_rfl
  have hp : 0 < log R := log_pos (by exact_mod_cast (show 1 < R by omega))
  calc
    _ ≤ ∏ p∈R.primesLE,Real.exp (256/(p:ℝ)) := by
      refine prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => ?_)
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp (256 * ∑ p∈R.primesLE,1/(p:ℝ)) := by
      rw [← Real.exp_sum,mul_sum]
      congr 1
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ Real.exp (4096+256*log (log R)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by
      rw [Real.exp_add,show (256:ℝ)=((256:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hp]

theorem compact_cube {S : Finset (Finset ℕ)} {R z N : ℕ} {B D : Finset ℕ → ℕ}
    (h : nice R z S B D) (hz : 0 < z) (hR : 16 ≤ R) (hs : 6000*z*(R^8)^2 ≤ N)
    {c : Finset ℕ → ℝ} {C : ℝ} (hc : ∀ T∈S, |c T| ≤ C) (H : ℕ) :
    |cubeMass N (sieveFn S B D c H)| ≤
      C^8 * (256*(N:ℝ)^6/z) * (Real.exp 4096*(log R)^256) := by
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
    refine (mul_le_mul hv (assign_full h hz hs H ha) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  rw [mass_expansion]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (harmonic16 hR h₀) (by positivity)

end
end Barycenter.Frequencies

-- CrossDivisors
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {R H : ℕ} {V : ℝ}

def effective (R : ℕ) : Prop := ∃ V : ℝ,0 ≤ V ∧ FewDiv R V ∧ V^4 ≤ R

lemma eventual_effective : ∀ᶠ R : ℕ in atTop,effective R := by
  obtain ⟨C,hc,h⟩ := card_divisors_le_rpow (by norm_num : 0 < (1:ℝ)/32)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (C^16)] with R hR
  change C^16 ≤ (R:ℝ) at hR
  let V := Real.sqrt (Real.sqrt R)
  have hv : 0 ≤ V := Real.sqrt_nonneg _
  have he : V^4=(R:ℝ) := by
    rw [show 4=2*2 by rfl,pow_mul]
    unfold V
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  refine ⟨V,hv,?_,he.le⟩
  intro d hd
  obtain ⟨h1,h2⟩ := mem_Icc.mp hd
  have hπ := pow_le_pow_left₀ (by positivity) (h d h1) 16
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),show 1/(32:ℝ)*((16:ℕ):ℝ)=1/2 by norm_num,
    ← Real.sqrt_eq_rpow] at hπ
  have hx : Real.sqrt d ≤ (R:ℝ) := (Real.sqrt_le_iff).mpr ⟨by positivity,by exact_mod_cast h2⟩
  apply le_of_pow_le_pow_left₀ (n:=8) (by decide) hv
  rw [← pow_mul,show 8=4*2 by rfl,pow_mul V,he,sq]
  exact hπ.trans (mul_le_mul hR hx (by positivity) (by positivity))
end
end Barycenter.Frequencies

-- CrossCost
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {R H : ℕ} {V : ℝ}

variable {z : ℕ}
lemma chain_ineq {r t z L w : ℝ} (hr : 1 ≤ r) (hz : 1 ≤ z) (hl : 1 ≤ L)
    (ht : 0 ≤ t) (hw : 0 ≤ w) (hw' : w ≤ 3*L) (hs : t*r*z ≤ L) :
    (r^2*t^3 + 2*(w^3*t)*(w+t))*r*z ≤ 217*L^256 := by
  have hr' : 0 ≤ r := by linarith
  have hz' : 0 ≤ z := by linarith
  have hl' : 0 ≤ L := by linarith
  have hm := (le_mul_of_one_le_right (mul_nonneg ht hr') hz).trans hs
  have hn := (le_mul_of_one_le_right ht hr).trans hm
  calc
    _ = (t*r)^2*(t*r*z)+2*w^3*(t*r*z)*(w+t) := by ring
    _ ≤ L^2*L+2*(3*L)^3*L*(3*L+L) := by gcongr
    _ = L^3+216*L^5 := by ring
    _ ≤ L^256+216*L^256 := by gcongr <;> norm_num
    _ = _ := by ring

lemma chain_est (hr : 1 ≤ R) (hz : 0 < z) (hl : 1 ≤ log R)
    (hs : 6000*z*R^3 ≤ N) :
    0 ≤ chainCost (R^2) N ∧ chainCost (R^2) N*R*z ≤ 217*(log R)^256 := by
  have hp : 1 ≤ R^2 := one_le_pow₀ hr
  have hL := (show (0:ℝ) ≤ 1 by norm_num).trans (logs_pos hp)
  have hT : 0 ≤ singleCost (R^2) N := by
    have h := (show (0:ℝ) ≤ 1 by norm_num).trans (logs_pos (one_le_pow₀ (n:=2) hp))
    unfold singleCost
    positivity
  constructor
  · unfold chainCost;positivity
  rw [chainCost,Nat.cast_pow]
  refine chain_ineq (by exact_mod_cast hr) (by exact_mod_cast hz) hl hT hL ?_ ?_
  · rw [logs,Nat.cast_pow,Real.log_pow]
    norm_num
    linarith
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hs
  have hm : 6000*(z:ℝ)*(R:ℝ)^3 ≤ N := by exact_mod_cast hs
  have hw : logs ((R^2)^2) ≤ 5*log R := by
    rw [logs,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
    norm_num
    linarith
  unfold singleCost
  rw [Nat.cast_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ 4*(R:ℝ)^2*(5*log R)*R*z := by gcongr
    _ = log R*(20*(z:ℝ)*(R:ℝ)^3) := by ring
    _ ≤ log R * N := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact le_trans (by gcongr;norm_num) hm

end
end Barycenter.Frequencies

-- CrossAvg
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {R H : ℕ} {V : ℝ}

variable {S : Finset (Finset ℕ)} {B D : Finset ℕ → ℕ} {c : Finset ℕ → ℝ} {C : ℝ} {z : ℕ}

lemma norm_expansion (h : nice R z S B D) (c : Finset ℕ → ℝ) (H N : ℕ) :
    ‖avgCube N (spectral R (harmonics S D c H))‖ =
    |cubeMass N (sieveFn S B D c H)|/(N:ℝ)^6 := by
  rw [avgCube,norm_div,norm_pow,Complex.norm_natCast]
  simp_rw [harmonics_expand h,← Complex.ofReal_prod,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs]
  rfl

lemma short_avg (h : nice R z S B D) (hz : 0 < z) (hr : 16 ≤ R)
    (hV : FewDiv R V) (hv : 0≤V) (hn : 0 < N)
    (hc : ∀ T∈S, |c T| ≤ C) (H : ℕ) :
    |cubeMass N (sieveFn S B D c H)|/(N:ℝ)^6 ≤
      C^8*(6*(V^4*chainCost (R^2) N)) + C^8*(256/z)*(Real.exp 4096*(log R)^256) := by
  let M := 6000*z*(R^8)^2 * R.factorial
  have hp := Nat.factorial_pos R
  have hm : 0 < M := by unfold M;positivity
  have hs : 6000*z*(R^8)^2 ≤ M := Nat.le_mul_of_pos_right _ hp
  have hd (d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ R) : d ∣ M :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial h1 h2) _
  let u := harmonics S D c H
  have hu : ∀ x∈pool R,‖u x‖ ≤ |C| * wt x :=
    fun x _ => harmonics_bound h (abs_nonneg C) (fun T ht => (hc T ht).trans (le_abs_self C)) H x
  have hh := bound_avg (abs_nonneg C) hu hn hm (by omega) hV hv hd
  rw [(show Even (8:ℕ) by decide).pow_abs] at hh
  rw [← norm_expansion h]
  refine (norm_le_norm_sub_add _ (avgCube M (spectral R u))).trans (add_le_add hh ?_)
  unfold u
  rw [norm_expansion h,div_le_iff₀ (by positivity)]
  exact (compact_cube h hz hr hs hc H).trans_eq (by ring)
end
end Barycenter.Frequencies

-- CrossBudget
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {R H : ℕ} {V : ℝ}

lemma budget16 :
    (6:ℝ)*217+256*Real.exp 4096 ≤ 256*Real.exp 4352 := by
  have hh : 1 ≤ Real.exp 4096 := Real.one_le_exp (by norm_num)
  have hd := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (256:ℝ)) (Real.exp_pos 4096).le
  rw [show (4352:ℝ)=4096+256 by norm_num,Real.exp_add]
  linarith only [hh,hd]

lemma merge_cost {r k z L c : ℝ} (h : k*r*z ≤ 217*L^256)
    (hk : 0≤k) (hv : V^4 ≤ r) (hz : 0 < z) :
    c^8*(6*(V^4*k)) + c^8*(256/z)*(Real.exp 4096*L^256) ≤
    c^8*(256/z)*(Real.exp 4352*L^256) := by
  have hh : k*V^4*z ≤ 217*L^256 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hk) hz.le).trans h
  calc
    _ = c^8*(6*(k*V^4*z)+256*Real.exp 4096*L^256)/z := by field_simp
    _ ≤ c^8*(6*(217*L^256)+256*Real.exp 4096*L^256)/z := by gcongr
    _ = c^8*((6*217+256*Real.exp 4096)*L^256)/z := by ring
    _ ≤ c^8*((256*Real.exp 4352)*L^256)/z := by gcongr;exact budget16
    _ = _ := by ring
end
end Barycenter.Frequencies

-- CrossTotal
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {x y v u : PairNat} {Q N L d a g : ℕ}
open AnalyticNumberTheory.ExponentialSums
variable {R H : ℕ} {V : ℝ}


theorem cross_cube {S : Finset (Finset ℕ)} {R z N : ℕ} {B D : Finset ℕ → ℕ}
    (h : nice R z S B D) (hz : 0 < z) (hR : 16 ≤ R) (hs : 6000*z*R^3 ≤ N) (he : effective R)
    {c : Finset ℕ → ℝ} {C : ℝ} (hc : ∀ T∈S, |c T| ≤ C) (H : ℕ) :
    |cubeMass N (sieveFn S B D c H)| ≤
      C^8 * (256*(N:ℝ)^6/z) * (Real.exp 4352*(log R)^256) := by
  obtain ⟨V,hv,hV,hw⟩ := he
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hs
  have hl : 1 ≤ log R :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (Real.exp_one_lt_d9.le.trans
      (le_trans (by norm_num) (show (16:ℝ) ≤ R by exact_mod_cast hR)))
  obtain ⟨h1,h2⟩ := chain_est (by omega) hz hl hs
  have hh := (short_avg h hz hR hV hv hN hc H).trans (merge_cost h2 h1 hw (by positivity))
  exact ((div_le_iff₀ (by positivity)).mp hh).trans_eq (by ring)

theorem weighted_cross {N R z : ℕ} {A B C : ℕ → ℕ → ℝ} {X Y Z : ℝ}
    (ha : uniform N A X) (hb : uniform N B Y) (hc : uniform N C Z)
    {S : Finset (Finset ℕ)} {b d : Finset ℕ → ℕ} (h : nice R z S b d)
    (hz : 0 < z) (hR : 16 ≤ R) (hs : 6000*z*R^3 ≤ N) (heff : effective R)
    {c : Finset ℕ → ℝ} {L : ℝ} (hl : ∀ T∈S, |c T| ≤ L) (H : ℕ) :
    corr N A B C (sieveFn S b d c H) ^ 8 ≤
      (N:ℝ)^24*(X*Y*Z*L)^8*(256*Real.exp 4352)*(log R)^256/z := by
  refine (box_bound ha hb hc _).trans ?_
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (cross_cube h hz hR hs heff hl H))
    (by positivity)).trans_eq (by ring)
theorem total_cross {N R z : ℕ} {A B C : ℕ → ℕ → ℝ} {X Y Z : ℝ}
    (ha : uniform N A X) (hb : uniform N B Y) (hc : uniform N C Z)
    {S : Finset (Finset ℕ)} {b d : Finset ℕ → ℕ} (h : nice R z S b d)
    (hz : 0 < z) (hR : 16 ≤ R) (hs : 6000*z*R^3 ≤ N) (heff : effective R) (H : ℕ) :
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
  have ht := weighted_cross ha hb hc h hz hR hs heff hl H
  simpa only [corr_linear,he,mul_one] using ht

end
end Barycenter.Frequencies

-- CrossShort
namespace Barycenter.Frequencies
open Finset Real Filter Triple Barycenter.Cube
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 100000
open Weigh
variable {N H : ℕ} {J : Plane N H} {X Y Z : ℝ}
variable {P : SetN} {z R k E : ℕ}
lemma short_cross (h : medium P z R) (hz : 0 < z) (hr : 16 ≤ R)
    (hzr : z ≤ R) (he : z^k*E ≤ R) (hs : 6000*z*R^3 ≤ N) (heff : effective R) (hb : Bound J X Y Z) :
    (∑ U∈trials E P,∑ T∈light z k,delta J U T)^8 ≤
      (N:ℝ)^24*(X*Y*Z)^8*(256*Real.exp 4352)*(log R)^256/z := by
  have ht := total_cross hb.ha hb.hb hb.hc (h.nice hzr he) hz hr hs heff H
  rw [Weigh.packed,sum_image h.inj] at ht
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
end Barycenter.Frequencies
#print axioms Barycenter.Frequencies.profile_sum
#print axioms Barycenter.Frequencies.avg_expansion
#print axioms Barycenter.Frequencies.bound_avg
#print axioms Barycenter.Frequencies.slice_expand
#print axioms Barycenter.Frequencies.harmonics_expand
#print axioms Barycenter.Frequencies.harmonics_bound
#print axioms Barycenter.Frequencies.harmonics_red
#print axioms Barycenter.Frequencies.compact_cube
#print axioms Barycenter.Frequencies.eventual_effective
#print axioms Barycenter.Frequencies.chain_est
#print axioms Barycenter.Frequencies.short_avg
#print axioms Barycenter.Frequencies.cross_cube
#print axioms Barycenter.Frequencies.weighted_cross
#print axioms Barycenter.Frequencies.total_cross
#print axioms Barycenter.Frequencies.short_cross
