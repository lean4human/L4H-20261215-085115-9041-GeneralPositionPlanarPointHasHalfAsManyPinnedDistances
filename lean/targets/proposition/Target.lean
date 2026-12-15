import Mathlib

def wishpool_target_prop : Prop :=
  let Plane := EuclideanSpace ℝ (Fin 2)
  ∀ A : Finset Plane, A.Nonempty →
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
      x ≠ y → y ≠ z → x ≠ z → ¬ Collinear ℝ ({x, y, z} : Set Plane)) →
    ∃ a ∈ A, A.card / 2 ≤ (A.image fun x => dist x a).card - 1
