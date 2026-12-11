import Mathlib

def wishpool_target_prop : Prop :=
  ∀ w : Polynomial ℝ →ₗ[ℝ] ℝ, w 1 = 1 →
    let momentSeries : PowerSeries ℝ :=
      PowerSeries.mk (fun n : ℕ => w (Polynomial.X ^ n))
    let cauchyPower : ℝ → (Polynomial ℝ →ₗ[ℝ] ℝ) := fun s =>
      let poweredSeries : PowerSeries ℝ :=
        (PowerSeries.exp ℝ).subst (s • PowerSeries.logOf momentSeries)
      (Polynomial.basisMonomials ℝ).constr ℝ
        (fun n : ℕ => PowerSeries.coeff n poweredSeries)
    let positivitySet : Set ℝ :=
      {s | 0 ≤ s ∧ ∀ p : Polynomial ℝ, 0 ≤ cauchyPower s (p ^ 2)}
    ∀ a b c : ℝ, a ∈ positivitySet → c ∈ positivitySet →
      a ≤ b → b ≤ c → b ∈ positivitySet
