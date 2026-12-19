import Target
import GHZSquashed

theorem wishpool_solution : wishpool_target_prop :=
  ⟨GHZNegativity.minimum, GHZSquashed.minimum⟩
