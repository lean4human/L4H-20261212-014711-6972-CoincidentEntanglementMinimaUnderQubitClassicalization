import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic

open Set

noncomputable def GHZEntropy.binaryEntropy (x : ℝ) : ℝ :=
  -(x * Real.log x + (1 - x) * Real.log (1 - x)) / Real.log 2

noncomputable def GHZEntropy.smallEigenvalue (d : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * d)) / 2

noncomputable def GHZEntropy.fromDeterminant (d : ℝ) : ℝ :=
  GHZEntropy.binaryEntropy (GHZEntropy.smallEigenvalue d)

theorem GHZEntropy.binaryEntropy_eq (x : ℝ) :
    GHZEntropy.binaryEntropy x = Real.binEntropy x / Real.log 2 := by
  unfold GHZEntropy.binaryEntropy Real.binEntropy
  simp only [Real.log_inv]
  congr 1
  ring

theorem GHZEntropy.continuous_fromDeterminant : Continuous GHZEntropy.fromDeterminant := by
  have hb : Continuous GHZEntropy.binaryEntropy := by
    have heq : GHZEntropy.binaryEntropy = (fun x => Real.binEntropy x / Real.log 2) :=
      funext GHZEntropy.binaryEntropy_eq
    rw [heq]
    exact Real.binEntropy_continuous.div_const _
  exact hb.comp (by unfold GHZEntropy.smallEigenvalue; fun_prop)

theorem GHZEntropy.smallEigenvalue_mem {d : ℝ} (hd0 : 0 ≤ d) :
    GHZEntropy.smallEigenvalue d ∈ Icc 0 (2⁻¹ : ℝ) := by
  have hroot : Real.sqrt (1 - 4 * d) ≤ 1 := by
    exact (Real.sqrt_le_sqrt (show 1 - 4 * d ≤ 1 by linarith)).trans_eq Real.sqrt_one
  have hnonneg := Real.sqrt_nonneg (1 - 4 * d)
  unfold GHZEntropy.smallEigenvalue
  exact ⟨by linarith, by norm_num; linarith⟩

theorem GHZEntropy.fromDeterminant_mono {d e : ℝ} (hd0 : 0 ≤ d) (hle : d ≤ e) :
    GHZEntropy.fromDeterminant d ≤ GHZEntropy.fromDeterminant e := by
  unfold GHZEntropy.fromDeterminant
  rw [GHZEntropy.binaryEntropy_eq, GHZEntropy.binaryEntropy_eq]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  apply Real.binEntropy_strictMonoOn.monotoneOn (GHZEntropy.smallEigenvalue_mem hd0)
    (GHZEntropy.smallEigenvalue_mem (hd0.trans hle))
  have hsqrt : Real.sqrt (1 - 4 * e) ≤ Real.sqrt (1 - 4 * d) :=
    Real.sqrt_le_sqrt (by linarith)
  unfold GHZEntropy.smallEigenvalue
  linarith

/-- Weighted entropy of two qubit branches is bounded by the entropy of the
average whenever its Bloch length is at most the averaged branch lengths. -/
theorem GHZEntropy.conditional_entropy_le {w z du dv d : ℝ}
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hweight : w + z = 1)
    (hdu : 0 ≤ du) (hdv : 0 ≤ dv) (hd : 0 ≤ d)
    (hb : Real.sqrt (1 - 4 * d) ≤
      w * Real.sqrt (1 - 4 * du) + z * Real.sqrt (1 - 4 * dv)) :
    w * GHZEntropy.fromDeterminant du + z * GHZEntropy.fromDeterminant dv ≤
      GHZEntropy.fromDeterminant d := by
  let x := GHZEntropy.smallEigenvalue du
  let y := GHZEntropy.smallEigenvalue dv
  let t := GHZEntropy.smallEigenvalue d
  have hx := GHZEntropy.smallEigenvalue_mem hdu
  have hy := GHZEntropy.smallEigenvalue_mem hdv
  have ht := GHZEntropy.smallEigenvalue_mem hd
  have hxy : w * x + z * y ∈ Icc 0 (2⁻¹ : ℝ) := by
    constructor
    · exact add_nonneg (mul_nonneg hw hx.1) (mul_nonneg hz hy.1)
    · have h₁ := mul_le_mul_of_nonneg_left hx.2 hw
      have h₂ := mul_le_mul_of_nonneg_left hy.2 hz
      linarith
  have hle : w * x + z * y ≤ t := by
    dsimp [x, y, t, GHZEntropy.smallEigenvalue]
    linarith
  have hj := Real.strictConcave_binEntropy.concaveOn.2
    (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1, hx.2.trans (by norm_num)⟩)
    (show y ∈ Icc (0 : ℝ) 1 from ⟨hy.1, hy.2.trans (by norm_num)⟩)
    hw hz hweight
  have hm := Real.binEntropy_strictMonoOn.monotoneOn hxy ht hle
  change w * Real.binEntropy x + z * Real.binEntropy y ≤
    Real.binEntropy (w * x + z * y) at hj
  unfold GHZEntropy.fromDeterminant
  simp only [GHZEntropy.binaryEntropy_eq, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (hj.trans hm) (Real.log_nonneg (by norm_num))

theorem GHZEntropy.sqrt_weighted_discriminant {w detSq : ℝ}
    (hw : 0 ≤ w) (hdet : 0 ≤ detSq) :
    w * Real.sqrt (1 - 4 * (detSq / w ^ 2)) = Real.sqrt (w ^ 2 - 4 * detSq) := by
  by_cases hzero : w = 0
  · subst w
    rw [zero_mul, eq_comm, Real.sqrt_eq_zero_of_nonpos]
    linarith
  have hcalc : w ^ 2 - 4 * detSq = w ^ 2 * (1 - 4 * (detSq / w ^ 2)) := by
    field_simp
  rw [hcalc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw]

open scoped Topology

/-- A branch with vanishing weight contributes continuously because its
entropy is bounded by one bit for every nonnegative determinant. -/
theorem GHZEntropy.continuous_weighted {X : Type*} [TopologicalSpace X] {weight detSq : X → ℝ}
    (hw : Continuous weight) (hd : Continuous detSq)
    (hd0 : ∀ x, 0 ≤ detSq x) :
    Continuous (fun x => weight x * GHZEntropy.fromDeterminant (detSq x / weight x ^ 2)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : weight x = 0
  · change Filter.Tendsto _ (𝓝 x) (𝓝 (weight x * _))
    rw [hx, zero_mul]
    have htend : Filter.Tendsto (fun y => |weight y|) (𝓝 x) (𝓝 (0 : ℝ)) := by
      simpa [hx] using (hw.abs.continuousAt (x := x)).tendsto
    refine squeeze_zero_norm (a := fun y => |weight y|) ?_ htend
    intro y
    let t := GHZEntropy.smallEigenvalue (detSq y / weight y ^ 2)
    have ht := GHZEntropy.smallEigenvalue_mem (div_nonneg (hd0 y) (sq_nonneg (weight y)))
    have h0 : 0 ≤ Real.binEntropy t :=
      Real.binEntropy_nonneg ht.1 (ht.2.trans (by norm_num))
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Real.binEntropy t / Real.log 2 ≤ 1 :=
      (div_le_one hlog).mpr (Real.binEntropy_le_log_two (p := t))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      GHZEntropy.fromDeterminant, GHZEntropy.binaryEntropy_eq]
    rw [abs_of_nonneg (div_nonneg h0 hlog.le)]
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  · exact hw.continuousAt.mul (GHZEntropy.continuous_fromDeterminant.continuousAt.comp
      (hd.continuousAt.div (hw.continuousAt.pow 2) (pow_ne_zero _ hx)))
