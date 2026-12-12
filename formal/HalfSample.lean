module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The sharper upper bound in (6) for an arbitrary finite price list.
The recursion enumerates all independent fair choices of the entries. -/
namespace Sample708
noncomputable section

def H (x : ℝ) := max (x-1) 0

def avg : List ℝ → ℝ → ℝ
  | [], t => H t
  | x :: xs, t => (avg xs t + avg xs (t+x))/2

theorem mean_shift (xs : List ℝ) (nn : ∀ x ∈ xs, 0 ≤ x)
    (t : ℝ) (ht : 1 ≤ t) : avg xs t = t - 1 + xs.sum / 2 := by
  induction xs generalizing t with
  | nil => simp [avg, H, max_eq_left (sub_nonneg.mpr ht)]
  | cons x xs ih =>
    have hx := nn x (by simp)
    have h := fun y (hy : y ∈ xs) => nn y (by simp [hy])
    rw [avg, ih h t ht, ih h (t+x) (by linarith), List.sum_cons]
    ring

private theorem complementary (xs : List ℝ) (nn : ∀ x ∈ xs, 0 ≤ x)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    avg xs a + avg xs b ≤ H (a + b + xs.sum) := by
  induction xs generalizing a b with
  | nil =>
    simp only [avg, List.sum_nil, add_zero, H]
    rcases le_total (a-1) 0 with h|h <;> rcases le_total (b-1) 0 with k|k <;>
      simp only [max_eq_left, max_eq_right, h, k] <;>
      linarith [le_max_left (a+b-1) 0, le_max_right (a+b-1) 0]
  | cons x xs ih =>
    have hx := nn x (by simp)
    have h := fun y (hy : y ∈ xs) => nn y (by simp [hy])
    have u := ih h (a+x) b (by linarith) hb
    have v := ih h a (b+x) ha (by linarith)
    rw [show a+x+b+xs.sum = a+b+(x+xs.sum) by ring] at u
    rw [show a+(b+x)+xs.sum = a+b+(x+xs.sum) by ring] at v
    rw [avg, avg, List.sum_cons]
    linarith

private theorem spread (xs : List ℝ) (a b c d t : ℝ)
    (h : a+b=c+d) (hca : c ≤ a) (hcb : c ≤ b) :
    avg xs (t+a) + avg xs (t+b) ≤ avg xs (t+c) + avg xs (t+d) := by
  induction xs generalizing t with
  | nil =>
    simp only [avg, H]
    have ld := le_max_left (t+d-1) 0
    have lc := le_max_left (t+c-1) 0
    have nd := le_max_right (t+d-1) 0
    have nc := le_max_right (t+c-1) 0
    rcases le_total (t+a-1) 0 with u|u <;> rcases le_total (t+b-1) 0 with v|v <;>
      simp only [max_eq_left, max_eq_right, u, v] <;> linarith
  | cons x xs ih =>
    simp only [avg, show ∀ y : ℝ, t+y+x = (t+x)+y by intro; ring]
    linarith [ih t, ih (t+x)]

/-- The factor 1/2 is sharp for prices 1 and 1. -/
theorem target (xs : List ℝ) (box : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    2 * avg xs 0 ≤ H xs.sum - min 1 (H xs.sum) / 2 := by
  match xs with
  | [] => norm_num [avg, H]
  | [x] =>
    have hx := (box x (by simp)).2
    norm_num [avg, H, max_eq_right (sub_nonpos.mpr hx)]
  | a::b::xs =>
    have ha := box a (by simp)
    have hb := box b (by simp)
    have ht := fun y (hy : y ∈ xs) => box y (by simp [hy])
    simp only [List.sum_cons, avg, zero_add]
    by_cases h : a + b ≤ 1
    · have h' := spread xs a b 0 (a+b) 0 (by ring) ha.1 hb.1
      simp only [zero_add] at h'
      have hi := target ((a+b)::xs) (by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨add_nonneg ha.1 hb.1, h⟩
        · exact ht y hy)
      simp only [avg, List.sum_cons, zero_add, add_assoc] at hi
      linarith
    · let c := a+b-1
      have hc : 0 ≤ c := by unfold c; linarith
      have eq : a+b=c+1 := by unfold c; ring
      have hs := spread xs a b c 1 0 eq (by unfold c; linarith [hb.2])
        (by unfold c; linarith [ha.2])
      simp only [zero_add] at hs
      have nn : ∀ y ∈ xs, 0 ≤ y := fun y hy => (ht y hy).1
      have comp := complementary xs nn 0 c (by norm_num) hc
      rw [zero_add] at comp
      have m := mean_shift xs nn 1 le_rfl
      have m' := mean_shift xs nn (a+b) (by linarith)
      have e : H (a+(b+xs.sum)) = c+xs.sum := by
        have hn : 0 ≤ xs.sum := by
          clear * - nn
          induction xs with
          | nil => simp
          | cons x ys ih =>
            rw [List.sum_cons]
            exact add_nonneg (nn x (by simp)) (ih fun y hy => nn y (by simp [hy]))
        unfold H
        rw [max_eq_left (by linarith)]
        unfold c; ring
      rw [e]
      have hmin : H (c+xs.sum) = c+xs.sum - min 1 (c+xs.sum) := by
        unfold H
        rcases le_total 1 (c+xs.sum) with h1|h1
        · rw [min_eq_left h1, max_eq_left (sub_nonneg.mpr h1)]
        · rw [min_eq_right h1, max_eq_right (sub_nonpos.mpr h1), sub_self]
      linarith
termination_by xs.length

end
end Sample708
