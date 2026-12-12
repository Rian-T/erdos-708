module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Closing708
open Finset
noncomputable section

def H (u : ℝ) : ℝ := max (u-1) 0
def D (u : ℝ) : ℝ := min 1 (H u)

/-- Pointwise bound before averaging the coupled decompositions. -/
theorem insertion (u v z : ℝ) (hz : 0 ≤ z) (hu : u ≤ v + z) :
    1-z ≤ max (2-u) 0 + D v := by
  unfold D H
  rcases le_total 1 (max (v-1) 0) with h|h
  · rw [min_eq_left h]; linarith [le_max_right (2-u) 0]
  · rw [min_eq_right h]; linarith [le_max_left (2-u) 0, le_max_left (v-1) 0]

theorem forced (s d w b : ℝ) (hs : 2-w ≤ s) (hd : 0 ≤ d)
    (h : 1 ≤ s+d) (hb : w ≤ b) :
    1 + max (1-b) 0 ≤ s+d := by
  rcases le_total (1-b) 0 with h'|h'
  · rwa [max_eq_right h', add_zero]
  · rw [max_eq_left h']; linarith

/-- Integrality absorbs the half-unit after rounding and repairs. -/
theorem finish (n l t b : ℕ) (opt charge : ℝ)
    (val : opt ≤ 2*n - l - charge + 1/2)
    (cost : (t:ℝ) - opt ≤ charge)
    (repair : b ≤ t+l) : b ≤ 2*n := by
  have h : (t:ℝ) + l < 2*n + 1 := by linarith
  have hi : t + l < 2*n + 1 := by exact_mod_cast h
  omega

private theorem sum_injection (E A : Finset ℕ) (f : ℕ → ℕ) (s : ℕ → ℝ)
    (inj : Set.InjOn f E) (sub : E.image f ⊆ A)
    (pos : ∀ a ∈ A, 0 ≤ s a) :
    (∑ p ∈ E, s (f p)) ≤ ∑ a ∈ A, s a := by
  rw [← sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg sub fun a ha _ => pos a ha

/-- Sum the available margins on two disjoint sets of sites. Q indexes the
matched edges on the forced side, P the remaining prime constraints.
The second injection is defined only away from p0. -/
theorem budget (P Q A I : Finset ℕ) (p0 : ℕ)
    (a f g : ℕ → ℕ) (s d t z fee : ℕ → ℝ) (opt raw : ℝ)
    (apart : Disjoint P Q)
    (ia : Set.InjOn a ↑(P ∪ Q)) (sa : (P ∪ Q).image a ⊆ A)
    (ifst : Set.InjOn f ↑(P ∪ Q)) (sf : (P ∪ Q).image f ⊆ I)
    (isnd : Set.InjOn g ((P ∪ Q).erase p0)) (sg : ((P ∪ Q).erase p0).image g ⊆ I)
    (sep : Disjoint ((P ∪ Q).image f) (((P ∪ Q).erase p0).image g))
    (ps : ∀ k ∈ A, 0 ≤ s k) (pd : ∀ k ∈ I, 0 ≤ d k)
    (cap : ∀ p ∈ P ∪ Q, t p ≤ 1)
    (fst : ∀ p ∈ P ∪ Q, t p ≤ d (f p))
    (snd : ∀ p ∈ (P ∪ Q).erase p0, t p ≤ d (g p))
    (free : ∀ p ∈ P, 1-z p ≤ s (a p) + t p)
    (forcedFee : ∀ p ∈ Q, 1+fee (f p) ≤ s (a p) + t p)
    (comparison : raw ≤ 2*A.card - (∑ k ∈ A, s k) - (∑ b ∈ I, d b)/2)
    (dual : opt = raw + ∑ b ∈ Q.image f, fee b) :
    opt ≤ 2*A.card - Q.card - (∑ p ∈ P, (1-z p)) + 1/2 := by
  let E := P ∪ Q
  have left := sum_injection E A a s ia sa ps
  have right : (∑ p ∈ E, d (f p)) + (∑ p ∈ E.erase p0, d (g p)) ≤
      ∑ b ∈ I, d b := by
    rw [← sum_image ifst, ← sum_image isnd, ← sum_union sep]
    exact sum_le_sum_of_subset_of_nonneg (union_subset sf sg) fun b hb _ => pd b hb
  have miss : (∑ p ∈ E, t p) ≤ (∑ p ∈ E.erase p0, t p) + 1 := by
    by_cases h : p0 ∈ E
    · have h' := sum_erase_add _ t h
      linarith [cap p0 h]
    · rw [erase_eq_of_notMem h]; linarith
  have paid : (∑ p ∈ P, (1-z p)) + (∑ p ∈ Q, (1+fee (f p))) ≤
      (∑ p ∈ E, s (a p)) + ∑ p ∈ E, t p := by
    rw [← sum_add_distrib, show E = P ∪ Q from rfl, sum_union apart]
    exact add_le_add (sum_le_sum free) (sum_le_sum forcedFee)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at paid
  rw [sum_image (ifst.mono (show (↑Q : Set ℕ) ⊆ ↑(P ∪ Q) by
    intro p hp; exact mem_union_right P hp))] at dual
  have h1 : (∑ p ∈ E, t p) ≤ ∑ p ∈ E, d (f p) := sum_le_sum fst
  have h2 : (∑ p ∈ E.erase p0, t p) ≤ ∑ p ∈ E.erase p0, d (g p) := sum_le_sum snd
  linarith

end
end Closing708
