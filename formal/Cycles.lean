module

public import DivisorIntervalTransfer
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Tactic.FieldSimp

/-! A recursive law for random multisets of prime powers. For a chosen prime
p, expose the cycle containing the first letter. Its length is uniform
from 1 to the exponent of p. No permutation space is needed. -/
@[expose] public section
namespace Interval708
open Finset
noncomputable section

abbrev Bag := Multiset ℕ
abbrev Test := Bag → ℝ
def push (q : ℕ) (f : Test) : Test := fun s => f (q ::ₘ s)

def E (n : ℕ) (f : Test) : ℝ :=
  if _h : 1 < n then
    (∑ i ∈ range (n.factorization n.minFac),
      E (n / n.minFac^(i+1)) (push (n.minFac^(i+1)) f)) / n.factorization n.minFac
  else f 0
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega)
    (one_lt_pow₀ (Nat.minFac_prime (by omega : n ≠ 1)).one_lt (by omega))

variable {n p q i : ℕ}

theorem part (hn : 0 < n) (hp : p.Prime) (hi : i ∈ range (n.factorization p)) :
    p^(i+1) ∣ n ∧ 0 < n / p^(i+1) ∧ n / p^(i+1) < n := by
  have hd := (hp.pow_dvd_iff_le_factorization hn.ne').mpr (Nat.succ_le_of_lt (mem_range.mp hi))
  exact ⟨hd, Nat.div_pos (Nat.le_of_dvd hn hd) (pow_pos hp.pos _),
    Nat.div_lt_self hn (one_lt_pow₀ hp.one_lt (by omega))⟩

theorem facpos (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    0 < (n.factorization p : ℝ) := by
  exact_mod_cast (hp.dvd_iff_one_le_factorization hn.ne').mp hd

theorem E_min (hn : 1 < n) (f : Test) :
    n.factorization n.minFac * E n f =
    ∑ i ∈ range (n.factorization n.minFac),
      E (n / n.minFac^(i+1)) (push (n.minFac^(i+1)) f) := by
  rw [E, dite_eq_left hn, mul_div_cancel₀ _ (facpos (by omega)
    (Nat.minFac_prime hn.ne') (Nat.minFac_dvd n)).ne']

private theorem other (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hd : q ∣ n) (hne : p ≠ q) (hi : i ∈ range (n.factorization p)) :
    (n / p^(i+1)).factorization q = n.factorization q ∧ q ∣ n / p^(i+1) := by
  obtain ⟨dvd,pos,_⟩ := part hn hp hi
  have eq : (n / p^(i+1)).factorization q = n.factorization q := by
    rw [Nat.factorization_div dvd, hp.factorization_pow]
    simp [Finsupp.single_eq_of_ne hne.symm]
  exact ⟨eq,(hq.dvd_iff_one_le_factorization pos.ne').mpr (eq.symm ▸
    (hq.dvd_iff_one_le_factorization hn.ne').mp hd)⟩

/-- Independence of the choice of the prime exposed first. -/
theorem E_prime (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) (f : Test) :
    n.factorization p * E n f =
    ∑ i ∈ range (n.factorization p), E (n / p^(i+1)) (push (p^(i+1)) f) := by
  induction n using Nat.strong_induction_on generalizing p f with
  | ind n ih =>
    have h1 := hp.one_lt.trans_le (Nat.le_of_dvd hn hd)
    let q := n.minFac
    have hq : q.Prime := Nat.minFac_prime h1.ne'
    have dq : q ∣ n := Nat.minFac_dvd n
    by_cases he : p = q
    · subst p; exact E_min h1 f
    have expand (u v : ℕ) (hu : u.Prime) (hv : v.Prime) (dv : v ∣ n) (ne : u ≠ v) :
        (n.factorization v : ℝ) *
          (∑ i ∈ range (n.factorization u), E (n / u^(i+1)) (push (u^(i+1)) f)) =
        ∑ i ∈ range (n.factorization u), ∑ j ∈ range (n.factorization v),
          E (n / u^(i+1) / v^(j+1)) (push (v^(j+1)) (push (u^(i+1)) f)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      obtain ⟨eq,dvd⟩ := other hn hu hv dv ne hi
      obtain ⟨_,pos,lt⟩ := part hn hu hi
      simpa only [eq] using ih _ lt pos hv dvd (push (u^(i+1)) f)
    apply mul_left_cancel₀ (facpos hn hq dq).ne'
    rw [mul_left_comm, show (n.factorization q : ℝ) * E n f = _ from E_min h1 f,
        expand p q hp hq dq he]
    change (n.factorization p : ℝ) *
      (∑ i ∈ range (n.factorization q), E (n / q^(i+1)) (push (q^(i+1)) f)) = _
    rw [expand q p hq hp hd (Ne.symm he), sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm (q ^ _)]
    congr 1
    funext s
    simp only [push, Multiset.cons_swap]

@[simp] theorem E_one (f : Test) : E 1 f = f 0 := by rw [E, dite_eq_right (by decide)]

theorem E_const (hn : 0 < n) (a : ℝ) : E n (fun _ => a) = a := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : 1 < n
    · have hp := Nat.minFac_prime h.ne'
      apply mul_left_cancel₀ (facpos hn hp (Nat.minFac_dvd n)).ne'
      rw [E_min h]
      conv_rhs => rw [← card_range (n.factorization n.minFac), ← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro i hi
      obtain ⟨_,pos,lt⟩ := part hn hp hi
      exact ih _ lt pos
    · rw [show n = 1 by omega, E_one]

theorem E_add (hn : 0 < n) (f g : Test) :
    E n (fun s => f s + g s) = E n f + E n g := by
  induction n using Nat.strong_induction_on generalizing f g with
  | ind n ih =>
    by_cases h : 1 < n
    · have hp := Nat.minFac_prime h.ne'
      apply mul_left_cancel₀ (facpos hn hp (Nat.minFac_dvd n)).ne'
      rw [mul_add, E_min h, E_min h, E_min h, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      obtain ⟨_,pos,lt⟩ := part hn hp hi
      exact ih _ lt pos (push _ f) (push _ g)
    · simp [show n = 1 by omega]

/-- Every realization has product n. -/
theorem E_mono (hn : 0 < n) {f g : Test}
    (hfg : ∀ s : Bag, s.prod = n → f s ≤ g s) : E n f ≤ E n g := by
  induction n using Nat.strong_induction_on generalizing f g with
  | ind n ih =>
    by_cases h : 1 < n
    · have hp := Nat.minFac_prime h.ne'
      apply le_of_mul_le_mul_left _ (facpos hn hp (Nat.minFac_dvd n))
      rw [E_min h, E_min h]
      apply sum_le_sum
      intro i hi
      obtain ⟨dvd,pos,lt⟩ := part hn hp hi
      apply ih _ lt pos
      intro s hs
      exact hfg (_ ::ₘ s) (by rw [Multiset.prod_cons,hs,Nat.mul_div_cancel' dvd])
    · rw [show n = 1 by omega,E_one,E_one]
      exact hfg 0 (by simp; omega)

end
end Interval708
