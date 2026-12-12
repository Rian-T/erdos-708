module

public import HalfCertificateCoefficients
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Parity pays for negative coefficients on every admissible multiset. -/
namespace Erdos708.ExactDistinctHinge

open Finset HalfDivisorSieve HalfSieveCoefficients HalfSample HalfSampleRows
  HalfRowCoefficients HalfSampleCertificate HalfCertificateCoefficients


private theorem eval_parity (xs : List Entry) (f : List Entry → ℤ) :
    eval xs f % 2 = f xs % 2 := by
  induction xs generalizing f with
  | nil => rfl
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    cases b
    · exact ih _
    · simp only [eval]
      have h := ih (fun m => f ((p,true)::m))
      omega

private theorem lower_plus_coeff {xs cap d X} (ord : ordered cap xs)
    (room : d * hits xs ≤ X) :
    0 ≤ (bounds xs d X).1 + (coef xs d X).1 := by
  have hp := eval_parity xs (fun m => (coef m d X).1)
  rw [(eval_coef xs d X).1] at hp
  have hl := (reference ord room).1
  have hc := (coef_bound xs d X).1
  omega

private theorem row_plus_coeff {z xs cap D X} (ord : ordered cap xs)
    (fit : D * hits xs ≤ X) (h : ℝ → ℝ) (hh : ∀ s, 0 ≤ h s) :
    0 ≤ row z xs D X h + rowCoeff z xs D X h := by
  unfold row rowCoeff
  rw [←one_mul (sample z xs (fun d s rest => h s * multiplier rest (D*d) X)),
      ←one_mul (sample z xs (fun d s rest =>
        (if D*d ≤ X then h s else 0) * ((coef rest (D*d) X).1:ℝ))),
      ←sample_lin, ←sample_zero z xs]
  apply sample_mono ord
  intro d s rest hr he
  have rr : D*d*hits rest ≤ X := by simpa [Nat.mul_assoc,he] using fit
  have hd : D*d ≤ X := (Nat.le_mul_of_pos_right _ (positive_hits hr)).trans rr
  have hn : (0:ℝ) ≤ ((bounds rest (D*d) X).1:ℝ) + ((coef rest (D*d) X).1:ℝ) := by
    exact_mod_cast lower_plus_coeff hr rr
  simp only [multiplier,ite_eq_left hd,one_mul,←mul_add]
  exact mul_nonneg (hh s) hn

private theorem pivot_paid {z : ℕ → ℝ} (hz : ∀ p, 0 ≤ z p) {v : ℝ} (hv : 0 ≤ v)
    {p X cap : ℕ} {xs : List Entry} (ord : ordered cap xs) (fit : p * hits xs ≤ X) :
    0 ≤ pivot z v p X xs + pivotCoeff z v p X xs ∧
    z p + (prices z xs).sum - 2*v ≤ pivot z v p X xs + pivotCoeff z v p X xs +
      2*(avg (hinge v) (prices z xs) 0 - hinge v 0) := by
  have h0 : hinge v 0 = 0 := max_eq_right (by linarith)
  induction xs generalizing cap with
  | nil =>
    simp only [prices,List.sum_nil,pivot,pivotCoeff,avg,marginal,zero_add,add_zero,h0]
    unfold hinge
    constructor <;> linarith [le_max_left (z p-v) 0,le_max_right (z p-v) 0]
  | cons e xs ih =>
    rcases e with ⟨r,b⟩
    obtain ⟨hr,_,ho⟩ := ord
    cases b
    · exact ih ho fit
    · have ft : p*r*hits xs ≤ X := by simpa [hits,Nat.mul_assoc] using fit
      have room : p*hits xs*r ≤ X := by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ft
      have fit' : p*hits xs ≤ X := (Nat.le_mul_of_pos_right _ hr).trans room
      have hn := row_plus_coeff (z:=z) ho ft _ (mixed_nonneg (v:=v) (hz r) (hz p))
      have hp := pivot_nonneg (v:=v) hz ho fit'
      constructor
      · simp only [pivot,pivotCoeff]; linarith
      · simp only [pivot,pivotCoeff,prices, List.sum_cons,pivot_exact ho room fit',avg,h0,
          marginal,avg_sub,avg_shift,zero_add]
        linarith [avg_hinge_lower v (prices z xs) (z p), avg_hinge_lower v (prices z xs) (z r)]

theorem reference_paid {z : ℕ → ℝ} (hz : ∀ p, 0 ≤ z p) {v : ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 1) {xs cap X} (ord : ordered cap xs) (fit : hits xs ≤ X) :
    hinge (v+1) (prices z xs).sum + max (-certCoeff z v X xs) 0 ≤ cert z v X xs := by
  have plain := cert_reference hz hv hv' ord fit
  suffices hh : hinge (v+1) (prices z xs).sum ≤ cert z v X xs + certCoeff z v X xs by
    rcases le_total (-certCoeff z v X xs) 0 with h|h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  clear plain
  induction xs generalizing cap with
  | nil => simp [prices,cert,certCoeff,hinge]; linarith
  | cons e xs ih =>
    rcases e with ⟨p,b⟩
    obtain ⟨hp,_,ho⟩ := ord
    cases b
    · exact ih ho fit
    · have ft : p * hits xs ≤ X := fit
      have room : hits xs * p ≤ X := by simpa [Nat.mul_comm] using ft
      have rt : hits xs ≤ X := (Nat.le_mul_of_pos_right _ hp).trans room
      obtain ⟨pos,low⟩ := pivot_paid hz hv ho ft
      rw [←cert_exact (z:=z) (v:=v) ho room rt] at low
      have tail := le_trans (le_max_right _ _) (cert_reference hz hv hv' ho rt)
      simp only [prices,List.sum_cons,cert,certCoeff,hinge]
      apply max_le <;> linarith

end Erdos708.ExactDistinctHinge
