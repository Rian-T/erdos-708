module

public import Guard

/-! Transfer on actual, untruncated valuations. Singleton coefficients
absorb excess costs. Coefficients beyond the interval length are nonnegative. -/
@[expose] public section
namespace Interval708
open Finset Closing708 Erdos708.DivisorIntervalTransfer
noncomputable section

def W (P : Finset ℕ) (z : ℕ → ℝ) (n : ℕ) := ∑ p ∈ P, z p * n.factorization p

def clip (w : ℕ → ℝ) (q : ℕ) := min 1 (w q)
def S (w : ℕ → ℝ) (n : ℕ) := E n (fun s => max (2 - Y (clip w) s) 0)
def T (w : ℕ → ℝ) (n : ℕ) := E n (fun s => D (Y (clip w) s))

structure Cost (w : ℕ → ℝ) : Prop where
  nn : ∀ q, 0 ≤ w q
  mul : ∀ a b, 0 < a → 0 < b → w (a*b) = w a + w b

theorem costW (P : Finset ℕ) (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p) :
    Cost (W P z) where
  nn _ := sum_nonneg fun p hp => mul_nonneg (hz p hp) (Nat.cast_nonneg _)
  mul a b ha hb := by
    simp [W,Nat.factorization_mul ha.ne' hb.ne', mul_add,sum_add_distrib]

variable {w : ℕ → ℝ} {n : ℕ}

theorem E_lower (hn : 0 < n) {a : ℝ} {f : Test}
    (h : ∀ s : Bag, s.prod = n → a ≤ f s) : a ≤ E n f :=
  (E_const hn a).symm.trans_le (E_mono hn h)

theorem E_upper (hn : 0 < n) {a : ℝ} {f : Test}
    (h : ∀ s : Bag, s.prod = n → f s ≤ a) : E n f ≤ a :=
  (E_mono (g:=fun _ => a) hn h).trans_eq (E_const hn a)

theorem S_nn (w : ℕ → ℝ) (hn : 0 < n) : 0 ≤ S w n :=
  E_lower hn (fun _ _ => le_max_right ..)
theorem T_nn (w : ℕ → ℝ) (hn : 0 < n) : 0 ≤ T w n :=
  E_lower hn (fun _ _ => le_min zero_le_one (le_max_right ..))
theorem T_le (w : ℕ → ℝ) (hn : 0 < n) : T w n ≤ 1 :=
  E_upper hn (fun _ _ => min_le_left ..)

def atom (w : ℕ → ℝ) (s : Bag) :=
  if s.card = 1 then w s.prod - clip w s.prod else 0

private theorem atom_sum (w : ℕ → ℝ) (s : Bag) (a : ℕ) :
    subsets (push a (atom w)) s = w a - clip w a := by
  induction s using Multiset.induction_on with
  | empty => simp [subsets,push,atom]
  | cons b s ih =>
    rw [subsets_cons,ih]
    have eq : push b (push a (atom w)) = fun _ => 0 := by
      funext t
      simp [push,atom]
    rw [eq]
    simp [subsets]

theorem total (hw : Cost w) (s : Bag) (hs : 0 < s.prod) :
    Y (clip w) s ≤ w s.prod ∧
    (Y (clip w) s = w s.prod ∨ 1 ≤ Y (clip w) s) := by
  induction s using Multiset.induction_on with
  | empty =>
    have h := hw.mul 1 1 (by decide) (by decide)
    simp only [one_mul] at h
    simp [Y,show w 1 = 0 by linarith]
  | cons a s ih =>
    rw [Multiset.prod_cons] at hs
    obtain ⟨ha,hb⟩ : 0 < a ∧ 0 < s.prod := ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul hs.ne'),Nat.pos_of_ne_zero (right_ne_zero_of_mul hs.ne')⟩
    obtain ⟨le,alt⟩ := ih hb
    have nonneg : 0 ≤ Y (clip w) s := by
      rcases alt with e|e
      · rw [e]; exact hw.nn _
      · linarith
    rw [Multiset.prod_cons,hw.mul a _ ha hb]
    have eq : Y (clip w) (a ::ₘ s) = clip w a + Y (clip w) s := by simp [Y]
    rw [eq]
    refine ⟨add_le_add (min_le_right ..) le,?_⟩
    rw [show clip w a = min 1 (w a) from rfl]
    rcases le_total 1 (w a) with h|h
    · rw [min_eq_left h]; right; linarith
    · rw [min_eq_right h]
      rcases alt with h'|h'
      · left; rw [h']
      · right; linarith [hw.nn a]

theorem S_floor (hw : Cost w) (hn : 0 < n) : 2-w n ≤ S w n := by
  apply E_lower hn
  intro s e
  have le := (total hw s (e.symm ▸ hn)).1
  rw [e] at le
  exact (sub_le_sub_left le _).trans (le_max_left ..)

def C (w : ℕ → ℝ) (X : ℕ) (s : Bag) :=
  coeff (clip w) X s + atom w s

private theorem full (hw : Cost w) (X : ℕ) (s : Bag) (hs : 0 < s.prod) :
    subsets (C w X) s = subsets (coeff (clip w) X) s + (w s.prod - Y (clip w) s) := by
  have eq : subsets (atom w) s = w s.prod - Y (clip w) s := by
    induction s using Multiset.induction_on with
    | empty =>
      have h := hw.mul 1 1 (by decide) (by decide)
      simp only [one_mul] at h
      simp [subsets,atom,Y,show w 1 = 0 by linarith]
    | cons a s ih =>
      rw [Multiset.prod_cons] at hs
      obtain ⟨ha,hb⟩ : 0 < a ∧ 0 < s.prod := ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul hs.ne'),Nat.pos_of_ne_zero (right_ne_zero_of_mul hs.ne')⟩
      rw [subsets_cons,atom_sum,ih hb,Multiset.prod_cons,hw.mul _ _ ha hb]
      simp only [Y,Multiset.map_cons,Multiset.sum_cons]
      ring
  rw [← eq]
  exact Multiset.sum_map_add

private theorem local_bounds (hw : Cost w) (X : ℕ) (s : Bag) (hs : 0 < s.prod) :
    let F := subsets (C w X) s
    let y := Y (clip w) s
    F + F + D y ≤ H (w s.prod) + H (w s.prod) ∧
    (s.prod ≤ X → w s.prod - 2 + max (2-y) 0 + max (-C w X s) 0 ≤ F) ∧
    (X < s.prod → 0 ≤ C w X s) := by
  obtain ⟨up,lo,out⟩ := cert_bounds (clip w) X s hs
    (fun p => ⟨le_min zero_le_one (hw.nn p),min_le_left ..⟩)
  have nn : 0 ≤ atom w s := by
    unfold atom; split
    · exact sub_nonneg.mpr (min_le_right ..)
    · exact le_rfl
  dsimp only
  rw [full hw X s hs]
  refine ⟨?_,?_,?_⟩
  · have eq : H (w s.prod) = H (Y (clip w) s) + (w s.prod - Y (clip w) s) := by
      obtain ⟨le,h|h⟩ := total hw s hs
      · simp [h]
      · unfold H
        rw [max_eq_left (sub_nonneg.mpr (h.trans le)),max_eq_left (sub_nonneg.mpr h)]
        ring
    linarith
  · intro h
    have loss := max_le_max_left (0:ℝ) (neg_le_neg (le_add_of_nonneg_right
      (a:=coeff (clip w) X s) nn))
    rw [max_comm,max_comm 0] at loss
    unfold C
    rcases le_total (2 - Y (clip w) s) 0 with k|k
    · rw [max_eq_right k]; linarith [lo h,le_max_left (Y (clip w) s-2) 0]
    · rw [max_eq_left k]; linarith [lo h,le_max_right (Y (clip w) s-2) 0]
  · intro h; simpa [C,out h] using nn

def c (w : ℕ → ℝ) (X n : ℕ) := E n (C w X)
def F (w : ℕ → ℝ) (X n : ℕ) := E n (subsets (C w X))

theorem target_bound (hw : Cost w) (X : ℕ) (hn : 0 < n) :
    F w X n + F w X n + T w n ≤ H (w n) + H (w n) := by
  unfold F T
  rw [← E_add hn,← E_add hn]
  apply E_upper hn
  intro s e
  exact e ▸ (local_bounds hw X s (e.symm ▸ hn)).1

theorem source_bound (hw : Cost w) (X : ℕ) (hn : 0 < n) (le : n ≤ X) :
    w n - 2 + S w n + max (-c w X n) 0 ≤ F w X n := by
  let L := fun s => max (-C w X s) 0
  have loss : max (-c w X n) 0 ≤ E n L := by
    apply max_le
    · have h : 0 ≤ E n L + c w X n := by
        unfold c
        rw [← E_add hn]
        exact E_lower hn fun s _ => by dsimp [L]; linarith [le_max_left (-C w X s) 0]
      linarith
    · exact E_lower hn (fun _ _ => le_max_right ..)
  apply (add_le_add_right loss _).trans
  unfold S F
  conv_lhs => lhs; lhs; rw [← E_const hn (w n - 2)]
  rw [← E_add hn,← E_add hn]
  apply E_mono hn
  intro s e
  subst n
  exact (local_bounds hw X s hn).2.1 le

theorem outside_nn (hw : Cost w) (X : ℕ) (h : X < n) : 0 ≤ c w X n := by
  apply E_lower (by omega)
  intro s e
  subst n
  exact (local_bounds hw X s (by omega)).2.2 h

end
end Interval708
