import GHZEntropy
import GHZNegativity

open GHZNegativity

noncomputable def GHZSquashed.initial (p : ℝ) : ℝ :=
  3 / 2 * GHZEntropy.fromDeterminant (marginalDeterminant p)

noncomputable def GHZSquashed.retained (p : ℝ) (u : Fin 2 → ℂ) : ℝ :=
  let (weight, determinantSq) := branchData p u
  weight * GHZEntropy.fromDeterminant (determinantSq / weight ^ 2)

private theorem marginalDeterminant_nonneg (p : ℝ) : 0 ≤ marginalDeterminant p := by
  have h := marginal_minimum p
  rw [marginal_minimizer] at h
  exact (by norm_num : (0 : ℝ) ≤ 1 / 5).trans h

private theorem branch_discriminant (p : ℝ) (u : Fin 2 → ℂ) :
    (branchData p u).1 *
      Real.sqrt (1 - 4 * ((branchData p u).2 / (branchData p u).1 ^ 2)) =
      ‖branchBloch p u‖ := by
  rw [GHZEntropy.sqrt_weighted_discriminant (branchWeight_nonneg p u)
    (branchDet_nonneg p u), ← branchBloch_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem retained_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {u v : Fin 2 → ℂ} (h : isMeasurement u v) :
    GHZSquashed.retained p u + GHZSquashed.retained p v ≤
      GHZEntropy.fromDeterminant (marginalDeterminant p) := by
  have hb : Real.sqrt (1 - 4 * marginalDeterminant p) ≤
      (branchData p u).1 *
        Real.sqrt (1 - 4 * ((branchData p u).2 / (branchData p u).1 ^ 2)) +
      (branchData p v).1 *
        Real.sqrt (1 - 4 * ((branchData p v).2 / (branchData p v).1 ^ 2)) := by
    rw [← initialBloch_norm_sq p hp0 hp1, Real.sqrt_sq (norm_nonneg _),
      branch_discriminant, branch_discriminant, ← branchBloch_add h]
    exact norm_add_le _ _
  exact GHZEntropy.conditional_entropy_le (branchWeight_nonneg p u) (branchWeight_nonneg p v)
    (branchWeight_add hp0 hp1 h)
    (div_nonneg (branchDet_nonneg p u) (sq_nonneg _))
    (div_nonneg (branchDet_nonneg p v) (sq_nonneg _))
    (marginalDeterminant_nonneg p) hb

private theorem retained_continuous (p : ℝ) : Continuous (GHZSquashed.retained p) := by
  exact GHZEntropy.continuous_weighted (branchWeight_continuous p) (branchDet_continuous p)
    (branchDet_nonneg p)

theorem GHZSquashed.minimum : coincidentMinimum GHZSquashed.initial GHZSquashed.retained := by
  have hmd : marginalDeterminant (2 / 5) = 1 / 5 := marginal_minimizer
  obtain ⟨u, v, huv, hu, hv⟩ := minimizingMeasurement
  let H := GHZEntropy.fromDeterminant
  have hr : GHZSquashed.retained (2 / 5) u + GHZSquashed.retained (2 / 5) v = H (1 / 5) := by
    unfold GHZSquashed.retained
    rw [hu, hv]
    norm_num
    ring
  refine ⟨(1 / 2) * H (1 / 5), ⟨⟨u, v, huv, ?_⟩, ?_⟩, ?_⟩
  · rw [GHZSquashed.initial, hmd, hr]
    ring
  · intro a b hab
    have hle := retained_le (2 / 5) (by norm_num) (by norm_num) hab
    rw [hmd] at hle
    rw [GHZSquashed.initial, hmd]
    change GHZSquashed.retained (2 / 5) a + GHZSquashed.retained (2 / 5) b ≤ H (1 / 5) at hle
    change _ ≤ (3 / 2) * H (1 / 5) - _
    linarith
  · intro p hp0 hp1
    have hmon := GHZEntropy.fromDeterminant_mono (marginalDeterminant_nonneg (2 / 5))
      (marginal_minimum p)
    refine ⟨mul_le_mul_of_nonneg_left hmon (by norm_num), ?_⟩
    obtain ⟨loss, hloss⟩ := optimumExists GHZSquashed.initial GHZSquashed.retained p
      (retained_continuous p)
    refine ⟨loss, hloss, ?_⟩
    obtain ⟨a, b, hab, hval⟩ := hloss.1
    have hle := retained_le p hp0 hp1 hab
    rw [hmd] at hmon
    change H (1 / 5) ≤ H (marginalDeterminant p) at hmon
    change GHZSquashed.retained p a + GHZSquashed.retained p b ≤ H (marginalDeterminant p) at hle
    rw [hval, GHZSquashed.initial]
    change _ ≤ (3 / 2) * H (marginalDeterminant p) - _
    linarith
