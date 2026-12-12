import Mathlib

def wishpool_target_prop : Prop :=
  let marginalDeterminant (p : ℝ) : ℝ := (5 * p ^ 2 - 4 * p + 8) / 36
  let binaryEntropy (x : ℝ) : ℝ :=
    -(x * Real.log x + (1 - x) * Real.log (1 - x)) / Real.log 2
  let entropyFromDeterminant (d : ℝ) : ℝ :=
    binaryEntropy ((1 - Real.sqrt (1 - 4 * d)) / 2)
  let initialNegativity (p : ℝ) : ℝ := 3 * Real.sqrt (marginalDeterminant p)
  let initialSquashed (p : ℝ) : ℝ := 3 / 2 * entropyFromDeterminant (marginalDeterminant p)
  let isMeasurement (u v : Fin 2 → ℂ) : Prop :=
    Complex.normSq (u 0) + Complex.normSq (u 1) = 1 ∧
    Complex.normSq (v 0) + Complex.normSq (v 1) = 1 ∧
    star (u 0) * v 0 + star (u 1) * v 1 = 0
  let branchData (p : ℝ) (u : Fin 2 → ℂ) : ℝ × ℝ :=
    let a : ℂ := (Real.sqrt (p / 2) : ℝ)
    let b : ℂ := (Real.sqrt ((1 - p) / 3) : ℝ)
    let topLeft := a * u 0 + b * u 1
    let offDiagonal := b * u 0
    let bottomRight := a * u 1
    let weight :=
      Complex.normSq topLeft + 2 * Complex.normSq offDiagonal + Complex.normSq bottomRight
    let determinantSq := Complex.normSq (topLeft * bottomRight - offDiagonal ^ 2)
    (weight, determinantSq)
  let retainedNegativity (p : ℝ) (u : Fin 2 → ℂ) : ℝ :=
    2 * Real.sqrt (branchData p u).2
  let retainedSquashed (p : ℝ) (u : Fin 2 → ℂ) : ℝ :=
    let (weight, determinantSq) := branchData p u
    weight * entropyFromDeterminant (determinantSq / weight ^ 2)
  let isOptimalLoss (initial : ℝ → ℝ) (retained : ℝ → (Fin 2 → ℂ) → ℝ)
      (p loss : ℝ) : Prop :=
    (∃ u v : Fin 2 → ℂ, isMeasurement u v ∧
      loss = initial p - (retained p u + retained p v)) ∧
    (∀ u v : Fin 2 → ℂ, isMeasurement u v →
      loss ≤ initial p - (retained p u + retained p v))
  let coincidentMinimum (initial : ℝ → ℝ) (retained : ℝ → (Fin 2 → ℂ) → ℝ) : Prop :=
    ∃ minimumLoss : ℝ,
      isOptimalLoss initial retained (2 / 5) minimumLoss ∧
      ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        initial (2 / 5) ≤ initial p ∧
          ∃ loss : ℝ, isOptimalLoss initial retained p loss ∧ minimumLoss ≤ loss
  coincidentMinimum initialNegativity retainedNegativity ∧
    coincidentMinimum initialSquashed retainedSquashed
