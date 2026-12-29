-- Derived from lixiang90/AnalyticNumberTheory-Lean, Apache License 2.0 (antsrc/LICENSE).
-- Adapted binary major arcs and mean to targets N < n <= 2*N, with cutoff N.
import AnalyticNumberTheory.AdditiveNumberTheory.GoldbachAsymptotic
import AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz
import AnalyticNumberTheory.AdditiveNumberTheory.GoldbachBinaryMajorArcs
import AnalyticNumberTheory.AdditiveNumberTheory.GoldbachBinaryMinorArcs

noncomputable section
open Finset MeasureTheory Filter
open scoped Classical Topology ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.PrimeDistribution
namespace AnalyticNumberTheory.AdditiveNumberTheory.Window
set_option maxHeartbeats 2500000

def truncated (N n : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, if i+j=n then Λ i * Λ j else 0

theorem binarySingularIntegral_half {N n : ℕ} (hn : N < n ∧ n ≤ N+N) :
    binarySingularIntegral N n (1/2) = ((N+N+1-n:ℕ):ℂ) := by
  have hmain (x : ℝ) : mainExpSum N x = expSum (fun _ => 1) (Icc 1 N) x := by
    simp [mainExpSum,expSum]
  have h := integral_expSum_mul_expSum_mul_e_neg_shift
    (fun _ => 1) (fun _ => 1) (Icc 1 N) (Icc 1 N) n (-(1/2))
  simp only [← hmain,← sq,one_pow,show (-(1/2):ℝ)+1=1/2 by norm_num] at h
  rw [binarySingularIntegral,h]
  have row (i : ℕ) : (∑ j ∈ Icc 1 N, if i+j=n then (1:ℂ) else 0) =
      if n ≤ N+i ∧ i < n then 1 else 0 := by
    by_cases hi : n ≤ N+i ∧ i<n
    · simp only [hi]
      simp_rw [show ∀ j : ℕ, i+j=n ↔ j=n-i from fun j => by omega]
      rw [sum_ite_eq']
      simp [mem_Icc,show 1 ≤ n-i by omega,show n-i ≤ N by omega]
    · simp only [hi,↓reduceIte]
      apply sum_eq_zero
      intro j hj
      have := mem_Icc.mp hj
      simp [show i+j≠n by omega]
  simp_rw [row]
  rw [← sum_filter]
  have hh : ((Icc 1 N).filter fun i => n ≤ N+i ∧ i<n) = Icc (n-N) N := by
    ext i
    simp only [mem_filter,mem_Icc]
    omega
  rw [hh,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc,show N+1-(n-N)=N+N+1-n by omega]

private theorem norm_binary_tail_integral_le {f : ℝ → ℂ} (hf : Continuous f)
    {H : ℝ} (hH : 0 < H) (hhalf : H ≤ 1 / 2)
    (hb : ∀ x ∈ Set.Icc H (1 / 2), ‖f x‖ ≤ 1 / (4 * x ^ 2)) :
    ‖∫ x in H..(1 / 2), f x‖ ≤ 1 / (4 * H) := by
  have hz : (0 : ℝ) ∉ Set.uIcc H (1 / 2) := by
    rw [Set.uIcc_of_le hhalf]
    exact fun h => hH.not_ge h.1
  have hc : ContinuousOn (fun x : ℝ => 1 / (4 * x ^ 2)) (Set.uIcc H (1 / 2)) := by
    apply continuousOn_const.div (continuous_const.mul (continuous_id.pow 2)).continuousOn
    intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hz hx
    change (4 : ℝ) * x ^ 2 ≠ 0
    exact mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero _ hx0)
  apply (intervalIntegral.norm_integral_le_integral_norm hhalf).trans
  apply (intervalIntegral.integral_mono_on hhalf (hf.norm.intervalIntegrable _ _)
    hc.intervalIntegrable hb).trans
  have he (x : ℝ) : 1 / (4 * x ^ 2) = (1 / 4) * x ^ (-2 : ℤ) := by
    simp [zpow_neg, div_mul_eq_div_mul_one_div, one_div, mul_comm]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, hz⟩)]
  norm_num
  field_simp [hH.ne']
  nlinarith [sq_nonneg H]

/-- Removing the two outer pieces of the unit period costs at most `1/(2H)`.
The bound is uniform in the truncation length `N`. -/
theorem norm_binarySingularIntegral_sub_le {N n : ℕ} (hn : N < n ∧ n ≤ N+N) {H : ℝ}
    (hH : 0 < H) (hhalf : H ≤ 1 / 2) :
    ‖binarySingularIntegral N n H - ((N+N+1-n : ℕ):ℂ)‖ ≤ 1 / (2 * H) := by
  let f := fun β : ℝ => mainExpSum N β ^ 2 * e (-β * n)
  have hf : Continuous f :=
    ((continuous_mainExpSum N).pow 2).mul (continuous_e.comp (continuous_neg.mul continuous_const))
  have hb {β : ℝ} (hβ : 0 < |β|) (hh : |β| ≤ 1 / 2) : ‖f β‖ ≤ 1 / (4 * |β| ^ 2) := by
    dsimp only [f]
    rw [norm_mul, norm_e, mul_one, norm_pow]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_mainExpSum_le_inv_two_abs N hβ hh) 2).trans_eq
    ring
  have hpos := norm_binary_tail_integral_le hf hH hhalf (fun x hx => by
    have hx0 : 0 < x := hH.trans_le hx.1
    simpa only [abs_of_pos hx0] using hb (abs_pos.mpr hx0.ne') (by simpa only [abs_of_pos hx0] using hx.2))
  have hneg := norm_binary_tail_integral_le (hf.comp continuous_neg) hH hhalf (fun x hx => by
    have hx0 : 0 < x := hH.trans_le hx.1
    simpa only [Function.comp_apply, abs_neg, abs_of_pos hx0] using
      hb (β := -x) (by simpa only [abs_neg, abs_of_pos hx0] using hx0) (by simpa only [abs_neg, abs_of_pos hx0] using hx.2))
  change ‖∫ x in H..(1 / 2), f (-x)‖ ≤ _ at hneg
  rw [intervalIntegral.integral_comp_neg] at hneg
  have h1 := intervalIntegral.integral_add_adjacent_intervals («μ» := volume)
    (hf.intervalIntegrable (-(1 / 2)) (-H)) (hf.intervalIntegrable (-H) H)
  have h2 := intervalIntegral.integral_add_adjacent_intervals («μ» := volume)
    (hf.intervalIntegrable (-(1 / 2)) H) (hf.intervalIntegrable H (1 / 2))
  rw [← binarySingularIntegral_half hn, binarySingularIntegral, binarySingularIntegral]
  change ‖(∫ x in (-H)..H, f x) - ∫ x in (-(1 / 2))..(1 / 2), f x‖ ≤ _
  rw [← h2, ← h1, show ∀ u v w : ℂ, v - (u + v + w) = -(u + w) by intros; ring, norm_neg]
  apply (norm_add_le _ _).trans
  exact (add_le_add hneg hpos).trans_eq (by ring)


theorem norm_binaryModelSum_sub_series_le {N n M : ℕ} (hn : 1 ≤ n) (hnN : N < n ∧ n ≤ N+N)
    (hM : 1 ≤ M) (hMN : 2*(M:ℝ)^2 ≤ N) :
    ‖(∑ q ∈ Icc 1 M, (singularTermBinary q n:ℂ)*binarySingularIntegral N n (1/(q*((N:ℝ)/M)))) -
      (goldbachBinarySingularSeries n:ℂ) * ((N+N+1-n:ℕ):ℂ)‖ ≤
      (N/(M:ℝ)^(1/8:ℝ))*binarySeriesMoment n := by
  let S := Icc 1 M
  let z := fun q : ℕ => (singularTermBinary q n:ℂ)
  let J := fun q : ℕ => binarySingularIntegral N n (1/(q*((N:ℝ)/M)))
  let c : ℂ := (N+N+1-n:ℕ)
  let b := fun q : ℕ => (q:ℝ)^(1/8:ℝ)*|singularTermBinary q n|
  have hMp : (0:ℝ)<M := by exact_mod_cast hM
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hr : 0 < (M:ℝ)^(1/8:ℝ) := Real.rpow_pos_of_pos hMp _
  have hn' : ‖c‖ ≤ N := by simpa [c] using (show ((N+N+1-n:ℕ):ℝ) ≤ N by exact_mod_cast (show N+N+1-n≤N by omega))
  let u := fun q : ℕ => if q∈S then z q*J q else 0
  have hu : Summable u := summable_of_ne_finset_zero (s := S) (fun q hq => by simp [u,hq])
  have hz : Summable (fun q => z q*c) := ((Complex.ofRealCLM.hasSum (summable_singularTermBinary hn).hasSum).summable).mul_right c
  have hu' : ∑' q, u q = ∑ q ∈ S, z q*J q := by
    rw [tsum_eq_sum (s := S) (fun q hq => by simp [u,hq])]
    exact sum_congr rfl (fun q hq => by simp [u,hq])
  have hz' : ∑' q, z q*c = (goldbachBinarySingularSeries n:ℂ)*c := by
    rw [tsum_mul_right]
    congr 1
    exact (Complex.ofReal_tsum _).symm
  have hpt (q : ℕ) : ‖u q-z q*c‖ ≤ (N/(M:ℝ)^(1/8:ℝ))*b q := by
    by_cases hq : q = 0
    · subst q; simp [u,z,b,S]
    have hqp : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero hq
    have hqr := Real.rpow_pos_of_pos hqp (1/8)
    have hfactor : N*((q:ℝ)/M)^(1/8:ℝ)*|singularTermBinary q n| = (N/(M:ℝ)^(1/8:ℝ))*b q := by
      rw [Real.div_rpow hqp.le hMp.le]
      dsimp [b]; ring
    rw [← hfactor]
    by_cases hs : q∈S
    · obtain ⟨hq1,hqM⟩ := mem_Icc.mp hs
      have hqM' : (q:ℝ) ≤ M := by exact_mod_cast hqM
      have hQ : 0 < (N:ℝ)/M := div_pos hNp hMp
      have hlarge : 2 ≤ (q:ℝ)*(N/M) := by
        have ht : 2 ≤ (N:ℝ)/M := (le_div_iff₀ hMp).mpr (by nlinarith)
        exact ht.trans (le_mul_of_one_le_left hQ.le (by exact_mod_cast hq1))
      have hj := norm_binarySingularIntegral_sub_le hnN (one_div_pos.mpr (mul_pos hqp hQ))
        (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hlarge)
      have hratio : (q:ℝ)/M ≤ ((q:ℝ)/M)^(1/8:ℝ) := by
        conv_lhs => rw [← Real.rpow_one ((q:ℝ)/M)]
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos hqp hMp)
          ((div_le_one hMp).mpr hqM') (by norm_num)
      have hj' : ‖J q-c‖ ≤ (N:ℝ)*((q:ℝ)/M)^(1/8:ℝ) := by
        apply hj.trans
        calc
          _ = (N:ℝ)*((q:ℝ)/M)/2 := by field_simp
          _ ≤ (N:ℝ)*((q:ℝ)/M) := by have := div_nonneg hqp.le hMp.le; nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_left hratio hNp.le
      simp only [u,hs,ite_true,← mul_sub,norm_mul,z,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hj' (abs_nonneg _)).trans_eq (mul_comm _ _)
    · have hMq : M ≤ q := by have : q ∉ Icc 1 M := hs; simp only [mem_Icc,not_and] at this; specialize this (by omega); omega
      have h1 : 1 ≤ ((q:ℝ)/M)^(1/8:ℝ) := Real.one_le_rpow ((one_le_div hMp).mpr (by exact_mod_cast hMq)) (by norm_num)
      simp only [u,hs,ite_false,zero_sub,norm_neg,norm_mul,z,Complex.norm_real,Real.norm_eq_abs]
      rw [mul_comm |singularTermBinary q n|]
      gcongr
      exact hn'.trans (le_mul_of_one_le_right hNp.le h1)
  have hb := (summable_binarySeriesMoment hn).mul_left ((N:ℝ)/(M:ℝ)^(1/8:ℝ))
  change ‖(∑ q ∈ S,z q*J q) - (goldbachBinarySingularSeries n:ℂ)*c‖ ≤ _
  rw [← hu', ← hz', ← hu.tsum_sub hz]
  calc
    _ ≤ ∑' q, ‖u q-z q*c‖ := norm_tsum_le_tsum_norm (hu.sub hz).norm
    _ ≤ ∑' q, (N/(M:ℝ)^(1/8:ℝ))*b q := (hu.sub hz).norm.tsum_le_tsum hpt hb
    _ = _ := by rw [tsum_mul_left]; rfl


theorem truncated_integral (N n : ℕ) :
    (truncated N n : ℂ) = representationIntegral (fun α => primeExpSum N α^2*e (-α*n)) := by
  rw [representationIntegral]
  simp only [primeExpSum,Nat.floor_natCast,sq,
    integral_expSum_mul_expSum_mul_e_neg]
  unfold truncated
  push_cast
  simp only [apply_ite Complex.ofReal,Complex.ofReal_mul,Complex.ofReal_zero]

/-- A quantitative mean bound at complementary rational-arc parameters.
Here D bounds the error of each linear major-arc approximation. -/
theorem sum_abs_goldbachBinary_sub_main_le {N M : ℕ} (hM : 1 ≤ M)
    (hNM : 2*(M:ℝ)^2 ≤ N) (hL : 1 ≤ Real.log N) {D C : ℝ} (hD : 0 ≤ D)
    (hC : ∑ n ∈ Ioc N (N+N), binarySeriesMoment n ≤ C*N)
    (happrox : ∀ q ∈ Icc 1 M, ∀ a ∈ coprimeResidues q, ∀ α ∈ majorArc q a ((N:ℝ)/M),
      ‖primeExpSum N α - (μ q:ℂ)/q.totient*mainExpSum N (α-a/q)‖ ≤ D) :
    ∑ n ∈ Ioc N (N+N), |truncated N n - goldbachBinarySingularSeries n*(N+N+1-n:ℕ)| ≤
      14*N*(M:ℝ)^2*D + N^2*C/(M:ℝ)^(1/8:ℝ) +
        30000*(N:ℝ)^2*(2/Real.sqrt M+(N:ℝ)^(-(1/5):ℝ))*(Real.log N)^5 := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0:ℝ)<M := by linarith
  have hn2 : (2:ℝ) ≤ N := by nlinarith
  have hn : (0:ℝ)<N := by linarith
  let Q := (N:ℝ)/M
  have hMQ : 2*(M:ℝ) ≤ Q := (le_div_iff₀ hm0).mpr (by nlinarith)
  have hQ : 0 < Q := div_pos hn hm0
  let Z := fun n : ℕ => fun α : ℝ => primeExpSum N α^2*e (-α*n)
  let U := fun n : ℕ => minorArcIntegral (Z n) M Q
  let B : ℝ := 10000 * (N * (M:ℝ)^(-(1/2):ℝ) + (N:ℝ)^(4/5:ℝ) +
        (N:ℝ)^(1/2:ℝ)*Q^(1/2:ℝ))*(Real.log N)^4
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hI : majorArcDenoms (M:ℝ) = Icc 1 M := by simp [majorArcDenoms]
  have hpt (n : ℕ) (hn' : n ∈ Ioc N (N+N)) :
      |truncated N n - goldbachBinarySingularSeries n*(N+N+1-n:ℕ)| ≤
      14*(M:ℝ)^2*D + (N/(M:ℝ)^(1/8:ℝ))*binarySeriesMoment n + ‖U n‖ := by
    have hnN := mem_Ioc.mp hn'
    have hn0 : 1 ≤ n := by omega
    have he : Function.Periodic (fun α : ℝ => e (-α*n)) 1 := by
      simpa only [Int.cast_neg,Int.cast_natCast,mul_neg,neg_mul] using e_periodic_mul_int (-(n:ℤ))
    have hper : Function.Periodic (Z n) 1 := by
      intro α
      dsimp only [Z]
      rw [periodic_primeExpSum N α]
      exact congrArg (_ * ·) (he α)
    have hc : Continuous (Z n) := ((continuous_primeExpSum N).pow 2).mul (continuous_e.comp (continuous_neg.mul continuous_const))
    have hdecomp := representationIntegral_eq_majorArcIntegral_add_minorArcIntegral_of_continuous hper hc hm hMQ
    have h1 := norm_goldbachBinary_majorArcIntegral_sub_le N n hm hMQ (fun _ => D) (by simpa only [hI] using happrox)
    rw [hI] at h1
    have hs : (∑ q ∈ Icc 1 M,(q.totient:ℝ)*(D*(7*N)*(2/(q*Q)))) ≤ 14*(M:ℝ)^2*D := by
      calc
        _ ≤ ∑ _q ∈ Icc 1 M, 14*M*D := by
          apply sum_le_sum
          intro q hq
          have hq0 : (0:ℝ)<q := by exact_mod_cast (mem_Icc.mp hq).1
          calc
            _ ≤ (q:ℝ)*(D*(7*N)*(2/(q*Q))) := by gcongr; exact_mod_cast Nat.totient_le q
            _ = _ := by dsimp [Q]; field_simp; ring
        _ = _ := by simp [nsmul_eq_mul]; ring
    have h2 := norm_binaryModelSum_sub_series_le hn0 hnN hM hNM
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,
      truncated_integral N n,hdecomp,add_sub_right_comm]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h1.trans hs) h2)
  have h2 := sum_sq_goldbachBinary_minorArcIntegral_le (by exact_mod_cast hn2) hm hMQ (Ioc N (N+N))
  change (∑ n ∈ Ioc N (N+N), ‖U n‖^2) ≤ B^2*(Chebyshev.psi N*Real.log N) at h2
  have hpsi : Chebyshev.psi N ≤ 7*N := by
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    exact (psi_le_const_mul_self hn.le).trans (mul_le_mul_of_nonneg_right (by linarith) hn.le)
  have hcs := sum_mul_sq_le_sq_mul_sq (Ioc N (N+N)) (fun _ => (1:ℝ)) (fun n => ‖U n‖)
  simp only [one_mul,one_pow,sum_const,Nat.card_Ioc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one] at hcs
  have hminor : (∑ n ∈ Ioc N (N+N), ‖U n‖) ≤ 3*B*N*Real.log N := by
    have hh : (∑ n ∈ Ioc N (N+N), ‖U n‖)^2 ≤ N*(B^2*(7*N*Real.log N)) := by
      exact hcs.trans (mul_le_mul_of_nonneg_left (h2.trans (by gcongr)) hn.le)
    have hr := mul_le_mul_of_nonneg_left (show 7*Real.log N ≤ 9*(Real.log N)^2 by nlinarith)
      (show 0 ≤ B^2*(N:ℝ)^2 by positivity)
    exact le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity) (by nlinarith)
  have hBr : B = 10000*N*(2/Real.sqrt M+(N:ℝ)^(-(1/5):ℝ))*(Real.log N)^4 := by
    have hr : (N:ℝ)^(4/5:ℝ) = N*(N:ℝ)^(-(1/5):ℝ) := by
      conv_rhs => lhs; rw [← Real.rpow_one (N:ℝ)]
      rw [← Real.rpow_add hn]; norm_num
    dsimp only [B,Q]
    rw [Real.rpow_neg hm0.le,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Real.sqrt_div hn.le,hr]
    field_simp; nlinarith [Real.sq_sqrt hn.le]
  calc
    _ ≤ _ := sum_le_sum hpt
    _ = N*(14*(M:ℝ)^2*D) + (N/(M:ℝ)^(1/8:ℝ))*(∑ n ∈ Ioc N (N+N),binarySeriesMoment n) + ∑ n ∈ Ioc N (N+N), ‖U n‖ := by
      simp [sum_add_distrib,mul_sum,nsmul_eq_mul]
    _ ≤ N*(14*(M:ℝ)^2*D) + (N/(M:ℝ)^(1/8:ℝ))*(C*N) + 3*B*N*Real.log N := by gcongr
    _ = _ := by rw [hBr]; ring

/-- Mean binary Goldbach asymptotic with a logarithmic saving of arbitrary
order. The constants are independent of the length of the averaging interval. -/
theorem goldbachBinaryWeighted_mean_isBigO (A : ℕ) :
    (fun N : ℕ => ∑ n ∈ Ioc N (N+N), |truncated N n -
      goldbachBinarySingularSeries n*(N+N+1-n:ℕ)|) =O[atTop]
      (fun N : ℕ => (N:ℝ)^2 / (Real.log N)^A) := by
  obtain ⟨C,hC,hmean⟩ := sum_binarySeriesMoment_le
  have hmom (N : ℕ) : ∑ n ∈ Ioc N (N+N), binarySeriesMoment n ≤ (2*C)*N := by
    have sub : Ioc N (N+N) ⊆ Ioc 0 (N+N) := Ioc_subset_Ioc (by omega) le_rfl
    have pos (n : ℕ) : 0 ≤ binarySeriesMoment n :=
      tsum_nonneg fun _ => by positivity
    have h := (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i)).trans (hmean (N+N))
    push_cast at h
    linarith
  let k := A+5
  let B := 8*(k+1)
  let K := 2*B+A
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have slow (c : ℝ) (j : ℕ) {b : ℝ} (hb : 0 < b) :
      ∀ᶠ N : ℕ in atTop, c*(Real.log N)^j ≤ (N:ℝ)^b := by
    have ho := (isLittleO_log_rpow_rpow_atTop (j:ℝ) hb).tendsto_div_nhds_zero
    have ht := ((tendsto_const_nhds (x := c)).mul ho).eventually (gt_mem_nhds (by simp : c*0<1))
    filter_upwards [hcast.eventually ht,eventually_ge_atTop (1:ℕ)] with N h hN
    change c*((Real.log N)^(j:ℝ)/(N:ℝ)^b)<1 at h
    rw [Real.rpow_natCast,← mul_div_assoc,div_lt_one (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)] at h
    exact h.le
  apply Asymptotics.IsBigO.of_bound (2*C+90014)
  filter_upwards [siegelWalfisz_primeExpSum_log_saving siegelWalfisz B K,
    slow 2 (2*B) (by norm_num : (0:ℝ)<1), slow 1 k (by norm_num : (0:ℝ)<1/5),
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 2,
    eventually_ge_atTop (2:ℕ)] with N hsw hsize hslow hL hN
  let L := Real.log N
  let m := ⌈L^k⌉₊
  let M := m^8
  have hL2 : 2 ≤ L := hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0<N)
  have hmlo : L^k ≤ (m:ℝ) := Nat.le_ceil _
  have hmhi : (m:ℝ) ≤ L^(k+1) := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ L^k by positivity)
    change (m:ℝ)<L^k+1 at ht
    have h1 := one_le_pow₀ hL1 (n := k)
    rw [pow_succ]
    linarith only [ht,h1,mul_le_mul_of_nonneg_left hL2 (zero_le_one.trans h1)]
  have hm1 : 1 ≤ m := by exact_mod_cast (one_le_pow₀ hL1 (n := k)).trans hmlo
  have hm1' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0:ℝ) < m := by linarith
  have hM : 1 ≤ M := Nat.one_le_pow 8 m hm1
  have hMhi : (M:ℝ) ≤ L^B := by
    dsimp only [M,B]
    rw [Nat.cast_pow,mul_comm 8,pow_mul]
    gcongr
  have hM2 : (M:ℝ)^2 ≤ L^(2*B) := by rw [mul_comm 2 B,pow_mul]; gcongr
  rw [Real.rpow_one] at hsize
  have hNM : 2*(M:ℝ)^2 ≤ N := (mul_le_mul_of_nonneg_left hM2 (by norm_num)).trans hsize
  have hroot : (M:ℝ)^(1/8:ℝ) = m := by
    dsimp only [M]
    rw [Nat.cast_pow,← Real.rpow_natCast (m:ℝ) 8,← Real.rpow_mul hm0.le]
    norm_num
  have hsqrt : (m:ℝ) ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    change (m:ℝ)^2 ≤ (m^8:ℕ)
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ hm1' (by decide)
  have h0 := sum_abs_goldbachBinary_sub_main_le hM hNM hL1
    (show 0 ≤ (N:ℝ)/L^K by positivity) (hmom N) (hsw M hM hMhi)
  change 1*L^k ≤ (N:ℝ)^(1/5:ℝ) at hslow
  rw [one_mul] at hslow
  have hmaj : 14*N*(M:ℝ)^2*((N:ℝ)/L^K) ≤ 14*N^2/L^A := by
    calc
      _ ≤ 14*N*L^(2*B)*((N:ℝ)/L^K) := by gcongr
      _ = _ := by dsimp only [K]; rw [pow_add]; field_simp
  have htr : (N:ℝ)^2*(2*C)/(M:ℝ)^(1/8:ℝ) ≤ (N:ℝ)^2*(2*C)/L^A := by
    rw [hroot]
    gcongr
    exact (pow_le_pow_right₀ hL1 (by dsimp [k]; omega : A ≤ k)).trans hmlo
  have hmi : (2/Real.sqrt M + (N:ℝ)^(-(1/5):ℝ))*L^5 ≤ 3/L^A := by
    rw [Real.rpow_neg hn.le, ← one_div]
    calc
      _ ≤ (2/L^k + 1/L^k)*L^5 := by gcongr; exact hmlo.trans hsqrt
      _ = _ := by dsimp only [k]; rw [pow_add]; field_simp; ring
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  refine h0.trans ?_
  change 14*N*(M:ℝ)^2*((N:ℝ)/L^K) + _ + (30000*(N:ℝ)^2)*_*L^5 ≤ _
  rw [mul_assoc (30000*(N:ℝ)^2)]
  exact (add_le_add (add_le_add hmaj htr) (mul_le_mul_of_nonneg_left hmi (by positivity))).trans_eq (by ring)


#print axioms goldbachBinaryWeighted_mean_isBigO
end AnalyticNumberTheory.AdditiveNumberTheory.Window




