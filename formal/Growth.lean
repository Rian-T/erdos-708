module

public import Interval

/-! Increasing the exponent either creates a singleton or lengthens the
distinguished cycle. This couples consecutive laws without counting cycles. -/
@[expose] public section
namespace Interval708
open Finset Closing708
noncomputable section

variable {n p : ℕ} {w : ℕ → ℝ}

theorem E_grow (hn : 0 < n) (hp : p.Prime) (f g : Test)
    (single : ∀ s, f s ≤ g (p ::ₘ s))
    (inc : ∀ i s, f (p^(i+1) ::ₘ s) ≤ g (p^(i+2) ::ₘ s)) :
    E n f ≤ E (p*n) g := by
  have pos := Nat.mul_pos hp.pos hn
  have hd := dvd_mul_right p n
  apply le_of_mul_le_mul_left _ (facpos pos hp hd)
  rw [E_prime pos hp hd,Nat.factorization_mul hp.ne_zero hn.ne',Finsupp.add_apply,
    hp.factorization_self,add_comm 1,Nat.cast_add_one,add_mul,one_mul,sum_range_succ']
  apply add_le_add
  · have eq : n.factorization p * E n f =
        ∑ i ∈ range (n.factorization p), E (n/p^(i+1)) (push (p^(i+1)) f) := by
      by_cases h : p ∣ n
      · exact E_prime hn hp h f
      · have := mt (hp.dvd_iff_one_le_factorization hn.ne').mpr h
        simp [show n.factorization p = 0 by omega]
    rw [eq]
    apply sum_le_sum
    intro i hi
    rw [pow_succ' p (i+1),Nat.mul_div_mul_left _ _ hp.pos,← pow_succ']
    exact E_mono (part hn hp hi).2.1 (fun s _ => inc i s)
  · rw [pow_one,Nat.mul_div_cancel_left _ hp.pos]
    exact E_mono hn (fun s _ => single s)

private theorem rise (hw : Cost w) (hp : p.Prime) (i : ℕ) (s : Bag) :
    Y (clip w) (p^(i+1) ::ₘ s) ≤ Y (clip w) (p^(i+2) ::ₘ s) ∧
    Y (clip w) (p^(i+2) ::ₘ s) ≤ Y (clip w) (p^(i+1) ::ₘ s) + w p := by
  simp only [Y,Multiset.map_cons,Multiset.sum_cons,clip,pow_succ p (i+1),
    hw.mul _ p (pow_pos hp.pos _) hp.pos]
  have := hw.nn p
  grind

theorem T_mul (hw : Cost w) (hn : 0 < n) (hp : p.Prime) :
    T w n ≤ T w (p*n) := by
  have mono : Monotone D :=
    fun _ _ h => min_le_min le_rfl (max_le_max (sub_le_sub_right h 1) le_rfl)
  apply E_grow hn hp
  · intro s
    apply mono
    simp only [Y,Multiset.map_cons,Multiset.sum_cons]
    exact le_add_of_nonneg_left (le_min zero_le_one (hw.nn p))
  · intro i s
    exact mono (rise hw hp i s).1

theorem T_dvd (hw : Cost w) {a b : ℕ} (hb : 0 < b) (h : a ∣ b) :
    T w a ≤ T w b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    obtain ⟨k,rfl⟩ := h
    by_cases h1 : k = 1
    · simp [h1]
    let p := k.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hd : p ∣ k := Nat.minFac_dvd k
    have eq : a*k = p*(a*(k/p)) := by rw [mul_left_comm,Nat.mul_div_cancel' hd]
    have hn : 0 < a*(k/p) := Nat.pos_of_ne_zero (right_ne_zero_of_mul (eq ▸ hb : 0 < p*(a*(k/p))).ne')
    have lt : a*(k/p) < a*k := by
      rw [eq]
      exact lt_mul_of_one_lt_left hn hp.one_lt
    rw [eq]
    exact (ih _ lt hn (dvd_mul_right ..)).trans (T_mul hw hn hp)

theorem one_factor (hw : Cost w) (hn : 0 < n) (hp : p.Prime) :
    1-w p ≤ S w (p*n) + T w n := by
  let f := fun s => 1-w p-D (Y (clip w) s)
  have gr : E n f ≤ S w (p*n) := by
    apply E_grow hn hp
    · intro s
      apply sub_le_iff_le_add.mpr
      apply insertion _ _ _ (hw.nn p)
      simp only [Y,Multiset.map_cons,Multiset.sum_cons]
      rw [add_comm]
      exact add_le_add_right (min_le_right ..) _
    · intro i s
      exact sub_le_iff_le_add.mpr (insertion _ _ _ (hw.nn p) (rise hw hp i s).2)
  have eq : E n f + T w n = 1-w p := by
    unfold T
    rw [← E_add hn]
    simp only [f,sub_add_cancel,E_const hn]
  exact eq.symm.trans_le (add_le_add_left gr _)

theorem W_prime (P : Finset ℕ) (z : ℕ → ℝ) (hp : p.Prime) :
    W P z p = if p ∈ P then z p else 0 := by
  simp [W,hp.factorization,Finsupp.single_apply,mul_ite]

end
end Interval708
