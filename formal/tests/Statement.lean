module

import Erdos708

/- The tests state the required types directly using standard objects. -/
open Finset

example : ∀ (n : ℕ) (A : Finset ℕ), A.card = n → (∀ a ∈ A, 2 ≤ a) →
    ∀ m : ℕ, 1 ≤ m → ∃ B : Finset ℕ, B ⊆ Ico m (m + A.sup id) ∧
      B.card ≤ 2 * n ∧ (∏ a ∈ A, a) ∣ (∏ b ∈ B, b) := _root_.erdos708

example : ∀ (A : Finset ℕ) (X : ℕ), (∀ a ∈ A, 1 ≤ a ∧ a ≤ X) →
    ∀ m : ℤ, ∃ B : Finset ℤ, B ⊆ Ico m (m + (X:ℤ)) ∧
      B.card ≤ 2 * A.card ∧ (∏ a ∈ A, (a:ℤ)) ∣ (∏ b ∈ B, b) := _root_.erdos708_int

example : ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 0 < n →
    ∃ k : ℕ, (k:ℝ) < (2+ε)*n ∧
      ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → ∀ m : ℕ, 1 ≤ m →
        ∃ B : Finset ℕ, B ⊆ Ico m (m + A.sup id) ∧ B.card ≤ k ∧
          (∏ a ∈ A, a) ∣ (∏ b ∈ B, b) := _root_.erdos708_eps

#print axioms erdos708
#print axioms erdos708_int
#print axioms erdos708_eps

open Filter

private def covers (n k : ℕ) :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → ∀ s : ℕ,
    ∃ B : Finset ℕ, B ⊆ Icc (s+1) (s+A.sup id) ∧ B.card ≤ k ∧
      (∏ x ∈ A, x) ∣ (∏ x ∈ B, x)

private noncomputable def leastSize (n : ℕ) := sInf {k : ℕ | covers n k}

example : ∀ n : ℕ, covers n (leastSize n) := _root_.Erdos708.attained
example : ∀ n : ℕ, leastSize n ≤ 2*n := _root_.Erdos708.erdos_708.variants.two_n
example : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (leastSize n : ℝ) ≤ (2+ε)*(n : ℝ) :=
  _root_.Erdos708.erdos_708

#print axioms Erdos708.attained
#print axioms Erdos708.erdos_708.variants.two_n
#print axioms Erdos708.erdos_708
