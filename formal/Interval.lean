module

public import Compare

@[expose] public section
namespace Interval708
open Finset Closing708 Erdos708.DivisorIntervalTransfer
noncomputable section

def seg (s X : ℕ) := Ico (s+1) (s+1+X)

variable {s n X : ℕ}

theorem mem_seg : n ∈ seg s X ↔ s < n ∧ n ≤ s+X := by
  simp only [seg,mem_Ico]; omega

theorem pos {n s X : ℕ} (h : n ∈ seg s X) : 0 < n :=
  lt_of_le_of_lt (Nat.zero_le _) (mem_seg.mp h).1

theorem sum_seg (f : ℕ → ℝ) (s X : ℕ) : ∑ b ∈ seg s X, f b = block f s X := by
  symm
  apply sum_bij' (fun k _ => s+k+1) (fun b _ => b-(s+1))
  · intro k hk; rw [mem_seg]; have := mem_range.mp hk; omega
  · intro b hb; have := mem_seg.mp hb; rw [mem_range]; omega
  · intro k hk; omega
  · intro b hb; have := mem_seg.mp hb; omega
  · intros; rfl

theorem multiples (d s X : ℕ) :
    X/d ≤ ((seg s X).filter (d ∣ ·)).card := by
  have hh := term d s X 1
  rw [initial_block,← sum_seg,← sum_filter] at hh
  simpa using hh

private theorem as_poly (w : ℕ → ℝ) (X : ℕ) (hn : 0 < n) (le : n ≤ s+X) :
    F w X n = poly (seg 0 (s+X)) (c w X) n := by
  unfold F poly c
  rw [E_split hn,← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  rw [mem_filter,mem_seg,Nat.mem_divisors,zero_add]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn,(Nat.le_of_dvd hn h.1).trans le⟩,h.1⟩,
    fun h => ⟨h.2,hn.ne'⟩⟩

theorem comparison {w : ℕ → ℝ} (hw : Cost w) (A : Finset ℕ) (s X : ℕ)
    (sub : A ⊆ seg 0 X) :
    (∑ a ∈ A, w a) - (∑ b ∈ seg s X, H (w b)) ≤
      2*A.card - (∑ a ∈ A, S w a) - (∑ b ∈ seg s X, T w b)/2 := by
  let G := poly (seg 0 (s+X)) (c w X)
  let L := fun n => max (-c w X n) 0
  let f := fun n => w n - 2 + S w n
  have hL : ∑ d ∈ seg 0 X, L d = ∑ d ∈ seg 0 (s+X), L d := by
    apply sum_subset
    · intro d hd; rw [mem_seg]; have := mem_seg.mp hd; omega
    · intro d hd miss
      have far : X < d := by rw [mem_seg] at miss; have := pos hd; omega
      exact max_eq_right (neg_nonpos.mpr (outside_nn hw _ far))
  have shift : ∑ a ∈ seg 0 X, G a ≤ (∑ b ∈ seg s X, G b) + ∑ d ∈ seg 0 X, L d := by
    rw [hL,sum_seg,sum_seg]
    exact polynomial_transfer ..
  have src : ∑ a ∈ A, f a ≤ (∑ a ∈ seg 0 X, G a) - ∑ d ∈ seg 0 X, L d := by
    rw [← sum_sub_distrib]
    apply (sum_le_sum_of_subset_of_nonneg (f:=f) sub ?_).trans
    · apply sum_le_sum
      intro a ha
      have le := (mem_seg.mp ha).2
      have h := source_bound hw X (pos ha) (by omega)
      rw [as_poly (s:=s) w X (pos ha) (by omega)] at h
      exact le_sub_iff_add_le.mpr h
    · intro a ha _
      dsimp [f]
      linarith [S_floor hw (pos ha)]
  have tgt : (∑ b ∈ seg s X, G b) + (∑ b ∈ seg s X, G b) + (∑ b ∈ seg s X, T w b) ≤
      (∑ b ∈ seg s X, H (w b)) + ∑ b ∈ seg s X, H (w b) := by
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro b hb
    have h := target_bound hw X (pos hb)
    rw [as_poly (s:=s) w X (pos hb) (mem_seg.mp hb).2] at h
    exact h
  simp only [f,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul] at src
  linarith

end
end Interval708
