import Mathlib

def wishpool_target_prop : Prop :=
  ∀ C : ℕ, 3 ≤ C →
    ∀ p q : ℕ → ℕ → ℝ,
      let channels : Finset (ℕ × ℕ) :=
        ((Finset.Icc 3 C).product (Finset.Icc 3 C)).filter
          (fun a => a.1 ≤ a.2 ∧ a.1 + a.2 - 2 ≤ C)
      let delta : ℕ → ℕ → ℝ := fun i j => if i = j then 1 else 0
      let flux : (ℕ → ℝ) → ℕ → ℕ → ℝ := fun Q i j =>
        p (min i j) (max i j) * Q i * Q j -
          q (min i j) (max i j) * Q (i + j - 2)
      let physical : (ℕ → ℝ) → Prop := fun Q =>
        (∀ k : ℕ, 3 ≤ k → k ≤ C → 0 < Q k) ∧
          Finset.sum (Finset.Icc 3 C) Q = 1
      let rhs : (ℕ → ℝ) → ℕ → ℝ := fun Q k =>
        (1 / 2 : ℝ) * Finset.sum (Finset.Icc 3 (k - 1))
          (fun i => flux Q i (k - i + 2) * (1 + delta i (k - i + 2)))
        - Finset.sum (Finset.Icc (k + 1) C)
          (fun i => flux Q k (i - k + 2) * (1 + delta i (2 * k - 2)))
        + Q k * Finset.sum channels (fun a => flux Q a.1 a.2)
      (∀ a ∈ channels, 0 < p a.1 a.2 ∧ 0 < q a.1 a.2) →
        ∀ D : ℕ → ℝ, physical D →
          (∀ a ∈ channels, flux D a.1 a.2 = 0) →
          ∀ Q : ℕ → ℝ, physical Q →
            (∀ k : ℕ, 3 ≤ k → k ≤ C → rhs Q k = 0) →
            ∀ k : ℕ, 3 ≤ k → k ≤ C → Q k = D k
