import Mathlib

open scoped Matrix

namespace GHZNegativity

noncomputable def marginalDeterminant (p : ℝ) : ℝ := (5 * p ^ 2 - 4 * p + 8) / 36

noncomputable def initialNegativity (p : ℝ) : ℝ := 3 * Real.sqrt (marginalDeterminant p)

def isMeasurement (u v : Fin 2 → ℂ) : Prop :=
  Complex.normSq (u 0) + Complex.normSq (u 1) = 1 ∧
  Complex.normSq (v 0) + Complex.normSq (v 1) = 1 ∧
  star (u 0) * v 0 + star (u 1) * v 1 = 0

private noncomputable def a (p : ℝ) : ℝ := Real.sqrt (p / 2)
private noncomputable def b (p : ℝ) : ℝ := Real.sqrt ((1 - p) / 3)

private noncomputable def x (p : ℝ) (u : Fin 2 → ℂ) : ℂ := (a p : ℂ) * u 0 + (b p : ℂ) * u 1
private noncomputable def y (p : ℝ) (u : Fin 2 → ℂ) : ℂ := (b p : ℂ) * u 0
private noncomputable def z (p : ℝ) (u : Fin 2 → ℂ) : ℂ := (a p : ℂ) * u 1

noncomputable def branchData (p : ℝ) (u : Fin 2 → ℂ) : ℝ × ℝ :=
  (Complex.normSq (x p u) + 2 * Complex.normSq (y p u) + Complex.normSq (z p u),
    Complex.normSq (x p u * z p u - y p u ^ 2))

noncomputable def retainedNegativity (p : ℝ) (u : Fin 2 → ℂ) : ℝ :=
  2 * Real.sqrt (branchData p u).2

def isOptimalLoss (initial : ℝ → ℝ) (retained : ℝ → (Fin 2 → ℂ) → ℝ)
    (p loss : ℝ) : Prop :=
  (∃ u v : Fin 2 → ℂ, isMeasurement u v ∧
    loss = initial p - (retained p u + retained p v)) ∧
  (∀ u v : Fin 2 → ℂ, isMeasurement u v → loss ≤ initial p - (retained p u + retained p v))

def coincidentMinimum (initial : ℝ → ℝ) (retained : ℝ → (Fin 2 → ℂ) → ℝ) : Prop :=
  ∃ minimumLoss : ℝ,
    isOptimalLoss initial retained (2 / 5) minimumLoss ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      initial (2 / 5) ≤ initial p ∧
        ∃ loss : ℝ, isOptimalLoss initial retained p loss ∧ minimumLoss ≤ loss

theorem marginal_minimum (p : ℝ) : marginalDeterminant (2 / 5) ≤ marginalDeterminant p := by
  unfold marginalDeterminant
  nlinarith [sq_nonneg (p - 2 / 5)]

theorem marginal_minimizer : marginalDeterminant (2 / 5) = 1 / 5 := by
  norm_num [marginalDeterminant]

private theorem a_sq (p : ℝ) (hp : 0 ≤ p) : a p ^ 2 = p / 2 :=
  Real.sq_sqrt (by positivity)

private theorem b_sq (p : ℝ) (hp : p ≤ 1) : b p ^ 2 = (1 - p) / 3 :=
  Real.sq_sqrt (by positivity)

private theorem complex_coeffs (c d : ℂ) :
    (star c * d).re = c.re * d.re + c.im * d.im ∧
    (star c * d).im = c.re * d.im - c.im * d.re := by
  constructor
  · simp [Complex.mul_re]
  · simp [Complex.mul_im]
    ring

private theorem column_relations {u v : Fin 2 → ℂ} (h : isMeasurement u v) :
    Complex.normSq (u 0) + Complex.normSq (v 0) = 1 ∧
    Complex.normSq (u 1) + Complex.normSq (v 1) = 1 ∧
    star (u 0) * u 1 + star (v 0) * v 1 = 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![u, v]
  have hr : M * Mᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj, ← Complex.ofReal_add, h.1]
    · have hc := congrArg star h.2.2
      simpa [M, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, add_comm] using hc
    · simpa [M, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, add_comm] using h.2.2
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj, ← Complex.ofReal_add, h.2.1]
  have hc : Mᴴ * M = 1 := mul_eq_one_comm.mp hr
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => (X 0 0).re) hc
  have h11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => (X 1 1).re) hc
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 1) hc
  refine ⟨?_, ?_, ?_⟩
  · simpa [M, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, Complex.mul_conj] using h00
  · simpa [M, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, Complex.mul_conj] using h11
  · simpa [M, Matrix.mul_apply, Fin.sum_univ_two] using h01

private theorem real_column_relations {u v : Fin 2 → ℂ} (h : isMeasurement u v) :
    (u 0).re ^ 2 + (u 0).im ^ 2 + (v 0).re ^ 2 + (v 0).im ^ 2 = 1 ∧
    (u 1).re ^ 2 + (u 1).im ^ 2 + (v 1).re ^ 2 + (v 1).im ^ 2 = 1 ∧
    (u 0).re * (u 1).re + (u 0).im * (u 1).im +
      (v 0).re * (v 1).re + (v 0).im * (v 1).im = 0 ∧
    (u 0).re * (u 1).im - (u 0).im * (u 1).re +
      ((v 0).re * (v 1).im - (v 0).im * (v 1).re) = 0 := by
  rcases column_relations h with ⟨h0, h1, h01⟩
  have hRe := congrArg Complex.re h01
  have hIm := congrArg Complex.im h01
  simp only [Complex.add_re, (complex_coeffs _ _).1, Complex.zero_re] at hRe
  simp only [Complex.add_im, (complex_coeffs _ _).2, Complex.zero_im] at hIm
  simp only [Complex.normSq_apply] at h0 h1
  exact ⟨by linear_combination h0, by linear_combination h1, by linear_combination hRe,
    hIm⟩

private noncomputable def off (p : ℝ) (u : Fin 2 → ℂ) : ℂ :=
  x p u * star (y p u) + y p u * star (z p u)

noncomputable def branchBloch (p : ℝ) (u : Fin 2 → ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Complex.normSq (x p u) - Complex.normSq (z p u),
    2 * (off p u).re, 2 * (off p u).im]

noncomputable def initialBloch (p : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![b p ^ 2, 2 * a p * b p, 0]

theorem branchBloch_norm_sq (p : ℝ) (u : Fin 2 → ℂ) :
    ‖branchBloch p u‖ ^ 2 = (branchData p u).1 ^ 2 - 4 * (branchData p u).2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [branchBloch, branchData, off, Fin.sum_univ_succ, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, pow_two]
  ring

theorem initialBloch_norm_sq (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖initialBloch p‖ ^ 2 = 1 - 4 * marginalDeterminant p := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [initialBloch, Fin.sum_univ_succ, mul_pow, a_sq p hp0, b_sq p hp1, marginalDeterminant]
  ring

theorem branchBloch_add {p : ℝ} {u v : Fin 2 → ℂ} (h : isMeasurement u v) :
    branchBloch p u + branchBloch p v = initialBloch p := by
  obtain ⟨h0, h1, hRe, hIm⟩ := real_column_relations h
  ext i
  fin_cases i
  · simp [branchBloch, initialBloch, x, z, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    linear_combination (a p)^2 * h0 + ((b p)^2 - (a p)^2) * h1 +
      (2 * a p * b p) * hRe
  · simp [branchBloch, initialBloch, off, x, y, z, Complex.mul_re, Complex.mul_im]
    linear_combination (2 * a p * b p) * h0 + (2 * (b p)^2 + 2 * a p * b p) * hRe
  · simp [branchBloch, initialBloch, off, x, y, z, Complex.mul_re, Complex.mul_im]
    linear_combination (2 * (b p)^2 - 2 * a p * b p) * hIm

theorem branchWeight_add {p : ℝ} {u v : Fin 2 → ℂ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : isMeasurement u v) :
    (branchData p u).1 + (branchData p v).1 = 1 := by
  obtain ⟨h0, h1, hRe, _⟩ := real_column_relations h
  have hNorm : 2 * (a p)^2 + 3 * (b p)^2 = 1 := by rw [a_sq p hp0, b_sq p hp1]; ring
  simp [branchData, x, y, z, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  linear_combination ((a p)^2 + 2 * (b p)^2) * h0 +
    ((a p)^2 + (b p)^2) * h1 + (2 * a p * b p) * hRe + hNorm

theorem branchWeight_nonneg (p : ℝ) (u : Fin 2 → ℂ) : 0 ≤ (branchData p u).1 := by
  unfold branchData
  nlinarith [Complex.normSq_nonneg (x p u), Complex.normSq_nonneg (y p u),
    Complex.normSq_nonneg (z p u)]

theorem branchDet_nonneg (p : ℝ) (u : Fin 2 → ℂ) : 0 ≤ (branchData p u).2 :=
  Complex.normSq_nonneg _

theorem branchWeight_continuous (p : ℝ) : Continuous (fun u => (branchData p u).1) := by
  unfold branchData x y z
  simp only [← Complex.sq_norm]
  fun_prop

theorem branchDet_continuous (p : ℝ) : Continuous (fun u => (branchData p u).2) := by
  unfold branchData x y z
  simp only [← Complex.sq_norm]
  fun_prop

theorem minimizingMeasurement :
    ∃ u v : Fin 2 → ℂ, isMeasurement u v ∧
      branchData (2 / 5) u = (1 / 2, 1 / 20) ∧
      branchData (2 / 5) v = (1 / 2, 1 / 20) := by
  let r : ℝ := 2 + Real.sqrt 5
  let s : ℝ := Real.sqrt (1 / (1 + r ^ 2))
  let t : ℝ := r * s
  have hr : r ^ 2 = 4 * r + 1 := by
    dsimp [r]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hd : 0 < 1 + r ^ 2 := by positivity
  have hs : s ^ 2 = 1 / (1 + r ^ 2) := Real.sq_sqrt (by positivity)
  have hUnit : s ^ 2 + t ^ 2 = 1 := by
    rw [show t ^ 2 = r ^ 2 * s ^ 2 by exact mul_pow r s 2, hs]
    field_simp
  have hRatio : t ^ 2 - s ^ 2 = 4 * s * t := by
    dsimp [t]
    linear_combination s ^ 2 * hr
  have hProduct : (s * t) ^ 2 = 1 / 20 := by
    nlinarith [congrArg (fun v : ℝ => v ^ 2) hUnit,
      congrArg (fun v : ℝ => v ^ 2) hRatio]
  let u : Fin 2 → ℂ := ![↑s, ↑t]
  let v : Fin 2 → ℂ := ![-↑t, ↑s]
  have hSame : b (2 / 5) = a (2 / 5) := by
    unfold a b
    congr 1
    norm_num
  have hA : a (2 / 5) ^ 2 = 1 / 5 := by
    rw [a_sq (2 / 5) (by norm_num)]
    norm_num
  have hCross : (a (2 / 5) * s + a (2 / 5) * t) ^ 2 +
      2 * (a (2 / 5) * s) ^ 2 + (a (2 / 5) * t) ^ 2 = 1 / 2 := by
    linear_combination (a (2 / 5)) ^ 2 *
      ((5 / 2 : ℝ) * hUnit - (1 / 2 : ℝ) * hRatio) + (5 / 2 : ℝ) * hA
  refine ⟨u, v, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa [u, Complex.normSq_apply, pow_two] using hUnit
    · simpa [v, Complex.normSq_apply, pow_two, add_comm] using hUnit
    · simp [u, v]
      ring
  · apply Prod.ext
    · simpa [branchData, x, y, z, u, hSame, Complex.normSq_apply, Complex.mul_re,
        Complex.mul_im, pow_two] using hCross
    · have hh : (a (2 / 5) * s + a (2 / 5) * t) * (a (2 / 5) * t) -
          (a (2 / 5) * s) ^ 2 = s * t := by
        linear_combination (a (2 / 5)) ^ 2 * hRatio + (5 * s * t) * hA
      simp [branchData, x, y, z, u, hSame, Complex.normSq_apply, Complex.mul_re,
        Complex.mul_im, pow_two] at hh hProduct ⊢
      rw [hh]
      exact hProduct
  · apply Prod.ext
    · have hh : (- (a (2 / 5) * t) + a (2 / 5) * s) ^ 2 +
          2 * (-(a (2 / 5) * t)) ^ 2 + (a (2 / 5) * s) ^ 2 = 1 / 2 := by
        linear_combination (a (2 / 5)) ^ 2 *
          ((5 / 2 : ℝ) * hUnit + (1 / 2 : ℝ) * hRatio) + (5 / 2 : ℝ) * hA
      simpa [branchData, x, y, z, v, hSame, Complex.normSq_apply, Complex.mul_re,
        Complex.mul_im, pow_two] using hh
    · have hh : (-(a (2 / 5) * t) + a (2 / 5) * s) * (a (2 / 5) * s) -
          (-(a (2 / 5) * t)) ^ 2 = -(s * t) := by
        linear_combination -(a (2 / 5)) ^ 2 * hRatio - (5 * s * t) * hA
      simp [branchData, x, y, z, v, hSame, Complex.normSq_apply, Complex.mul_re,
        Complex.mul_im, pow_two] at hh hProduct ⊢
      rw [hh]
      simpa using hProduct

theorem optimumExists (initial : ℝ → ℝ) (retained : ℝ → (Fin 2 → ℂ) → ℝ)
    (p : ℝ) (hcontinuous : Continuous (retained p)) :
    ∃ loss : ℝ, isOptimalLoss initial retained p loss := by
  let allowed : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
    {basis | isMeasurement basis.1 basis.2}
  have hClosed : IsClosed allowed := by
    apply IsClosed.inter
    · change IsClosed {c : (Fin 2 → ℂ) × (Fin 2 → ℂ) |
        Complex.normSq (c.1 0) + Complex.normSq (c.1 1) = 1}
      apply isClosed_eq _ continuous_const
      simp only [← Complex.sq_norm]
      fun_prop
    · apply IsClosed.inter
      · change IsClosed {c : (Fin 2 → ℂ) × (Fin 2 → ℂ) |
          Complex.normSq (c.2 0) + Complex.normSq (c.2 1) = 1}
        apply isClosed_eq _ continuous_const
        simp only [← Complex.sq_norm]
        fun_prop
      · change IsClosed {c : (Fin 2 → ℂ) × (Fin 2 → ℂ) |
          star (c.1 0) * c.2 0 + star (c.1 1) * c.2 1 = 0}
        apply isClosed_eq _ continuous_const
        fun_prop
  have normBound {q : Fin 2 → ℂ} (hq : Complex.normSq (q 0) + Complex.normSq (q 1) = 1) :
      ‖q‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).1
    rw [Complex.sq_norm]
    fin_cases i
    · change Complex.normSq (q 0) ≤ (1 : ℝ) ^ 2
      nlinarith [Complex.normSq_nonneg (q 1)]
    · change Complex.normSq (q 1) ≤ (1 : ℝ) ^ 2
      nlinarith [Complex.normSq_nonneg (q 0)]
  have hBounded : Bornology.IsBounded allowed := by
    apply (Metric.isBounded_closedBall (x := (0 : (Fin 2 → ℂ) × (Fin 2 → ℂ))) (r := 1)).subset
    intro c hc
    change isMeasurement c.1 c.2 at hc
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨normBound hc.1, normBound hc.2.1⟩
  have hCompact := Metric.isCompact_of_isClosed_isBounded hClosed hBounded
  obtain ⟨u, v, huv, _⟩ := minimizingMeasurement
  have hNonempty : allowed.Nonempty := ⟨(u, v), huv⟩
  let f : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℝ := fun c => retained p c.1 + retained p c.2
  have hCont : Continuous f := (hcontinuous.comp continuous_fst).add
    (hcontinuous.comp continuous_snd)
  obtain ⟨best, hbest, hmax⟩ := hCompact.exists_isMaxOn hNonempty hCont.continuousOn
  refine ⟨initial p - f best, ⟨best.1, best.2, hbest, rfl⟩, ?_⟩
  intro u v huv
  have hf : f (u, v) ≤ f best := hmax (show (u, v) ∈ allowed from huv)
  exact sub_le_sub_left hf _

private noncomputable def extendedBranch (p : ℝ) (u : Fin 2 → ℂ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![(branchBloch p u) 0, (branchBloch p u) 1, (branchBloch p u) 2,
    retainedNegativity p u]

private theorem extendedBranch_norm_sq (p : ℝ) (u v : Fin 2 → ℂ) :
    ‖extendedBranch p u + extendedBranch p v‖ ^ 2 =
      ‖branchBloch p u + branchBloch p v‖ ^ 2 +
        (retainedNegativity p u + retainedNegativity p v) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, extendedBranch, Fin.sum_univ_succ]
  ring

private theorem extendedBranch_norm (p : ℝ) (u : Fin 2 → ℂ) :
    ‖extendedBranch p u‖ = (branchData p u).1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (branchWeight_nonneg p u)).1
  have heq : ‖extendedBranch p u‖ ^ 2 =
      ‖branchBloch p u‖ ^ 2 + retainedNegativity p u ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, extendedBranch, Fin.sum_univ_succ]
    ring
  rw [heq, branchBloch_norm_sq]
  simp [retainedNegativity, mul_pow, Real.sq_sqrt (branchDet_nonneg p u)]
  ring

theorem negativity_bound {p : ℝ} {u v : Fin 2 → ℂ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : isMeasurement u v) :
    retainedNegativity p u + retainedNegativity p v ≤ 2 * Real.sqrt (marginalDeterminant p) := by
  have hTriangle := norm_add_le (extendedBranch p u) (extendedBranch p v)
  rw [extendedBranch_norm, extendedBranch_norm, branchWeight_add hp0 hp1 h] at hTriangle
  have hSq := (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 hTriangle
  rw [extendedBranch_norm_sq, branchBloch_add h, initialBloch_norm_sq p hp0 hp1] at hSq
  have hd : 0 ≤ marginalDeterminant p := le_trans (by rw [marginal_minimizer]; norm_num)
    (marginal_minimum p)
  apply (sq_le_sq₀ (by unfold retainedNegativity; positivity) (by positivity)).1
  rw [mul_pow, Real.sq_sqrt hd]
  nlinarith

private theorem retainedNegativity_continuous (p : ℝ) : Continuous (retainedNegativity p) := by
  exact continuous_const.mul (Real.continuous_sqrt.comp (branchDet_continuous p))

theorem minimum : coincidentMinimum initialNegativity retainedNegativity := by
  let min : ℝ := Real.sqrt (marginalDeterminant (2 / 5))
  refine ⟨min, ?_, ?_⟩
  · constructor
    · obtain ⟨u, v, h, hu, hv⟩ := minimizingMeasurement
      refine ⟨u, v, h, ?_⟩
      have hs : Real.sqrt (1 / 5 : ℝ) = 2 * Real.sqrt (1 / 20 : ℝ) := by
        apply (sq_eq_sq₀ (by positivity) (by positivity)).1
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      simp only [min, initialNegativity, retainedNegativity, hu, hv, marginal_minimizer]
      linarith
    · intro u v huv
      have hb := negativity_bound (p := 2 / 5) (by norm_num) (by norm_num) huv
      dsimp [min, initialNegativity]
      linarith
  · intro p hp0 hp1
    have hb := Real.sqrt_le_sqrt (marginal_minimum p)
    refine ⟨by dsimp [initialNegativity]; linarith, ?_⟩
    obtain ⟨loss, hloss⟩ := optimumExists initialNegativity retainedNegativity p
      (retainedNegativity_continuous p)
    refine ⟨loss, hloss, ?_⟩
    obtain ⟨u, v, huv, hEq⟩ := hloss.1
    rw [hEq]
    have hRetained := negativity_bound hp0 hp1 huv
    dsimp [min, initialNegativity]
    linarith

end GHZNegativity
