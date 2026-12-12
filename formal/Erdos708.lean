module

public import Cover

/-! Erdős–Surányi interval products, problem 708. The size of the
selected set is bounded above. All statements include the empty source. -/
@[expose] public section
open Finset
namespace Interval708

/-- Cover any set in [1,X] inside any shifted positive block of length X. -/
theorem interval (A : Finset ℕ) (s X : ℕ) (ha : A ⊆ seg 0 X) :
    ∃ B ⊆ seg s X, B.card ≤ 2*A.card ∧ (∏ a ∈ A, a) ∣ (∏ b ∈ B, b) := by
  obtain ⟨P,Q,a,sp⟩ := split_primes (primes X) A
  obtain ⟨f,g,st⟩ := sites (P ∪ Q) a s X (fun p hp =>
    ⟨prime (sp.sub hp),ha (sp.edge p hp).1,(sp.edge p hp).2⟩)
  have within : Q.image f ⊆ seg s X :=
    image_subset_iff.mpr fun p hp => (st.first p (mem_union_right P hp)).1
  obtain ⟨B,z,hb,inc,hz,cov,price⟩ := forced_cover P A (seg s X) (Q.image f) within
    (fun p hp => capacity ha s p (sp.sub (mem_union_left Q hp)))
  obtain ⟨U,hu,size,dvd⟩ := repair ha sp st hb inc cov
  exact ⟨U,hu,Closing708.finish A.card Q.card B.card U.card _ _
    (estimate ha sp st z hz) (sub_le_iff_le_add'.mpr price) size,dvd⟩

end Interval708

/-- The strong bound for the usual positive-integer formulation.
The interval consists of m through m + max A - 1. -/
theorem erdos708 (n : ℕ) (A : Finset ℕ) (size : A.card = n)
    (lo : ∀ a ∈ A, 2 ≤ a) (m : ℕ) (hm : 1 ≤ m) :
    ∃ B ⊆ Ico m (m + A.sup id), B.card ≤ 2*n ∧ (∏ a ∈ A, a) ∣ (∏ b ∈ B, b) := by
  have sub : A ⊆ Interval708.seg 0 (A.sup id) := by
    intro a ha
    rw [Interval708.mem_seg,zero_add]
    exact ⟨lt_of_lt_of_le (by decide) (lo a ha),le_sup (f:=id) ha⟩
  simpa only [Interval708.seg,Nat.sub_add_cancel hm,size] using
    Interval708.interval A (m-1) (A.sup id) sub

/-- The same bound for any integer interval, including negative terms
and intervals crossing zero, with length an arbitrary upper bound on A. -/
theorem erdos708_int (A : Finset ℕ) (X : ℕ) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ X) (m : ℤ) :
    ∃ B ⊆ Ico m (m + (X:ℤ)), B.card ≤ 2*A.card ∧
      (∏ a ∈ A, (a:ℤ)) ∣ (∏ b ∈ B, b) := by
  by_cases empty : A = ∅
  · exact ⟨∅,empty_subset _,by simp,by simp [empty]⟩
  by_cases zero : m ≤ 0 ∧ 0 < m + (X:ℤ)
  · have := card_pos.mpr (ne_empty_iff_nonempty.mp empty)
    exact ⟨{0},singleton_subset_iff.mpr (mem_Ico.mpr zero),by simp; omega,by simp⟩
  have rep : ∃ (s : ℕ) (f : ℕ → ℤ), Function.Injective f ∧ (∀ b, (f b).natAbs = b) ∧
      ∀ b ∈ Interval708.seg s X, f b ∈ Ico m (m+(X:ℤ)) := by
    by_cases h : 0 < m
    · refine ⟨(m-1).toNat,fun b => b,fun _ _ e => by simpa using e,Int.natAbs_natCast,?_⟩
      intro b hb
      rw [Interval708.mem_seg] at hb
      exact mem_Ico.mpr (by dsimp; omega)
    · refine ⟨(-m-X).toNat,fun b => -(b:ℤ),fun _ _ e => by simpa using e,by simp,?_⟩
      intro b hb
      rw [Interval708.mem_seg] at hb
      exact mem_Ico.mpr (by dsimp; omega)
  obtain ⟨s,f,inj,absf,mem⟩ := rep
  obtain ⟨B,hb,cost,dvd⟩ := Interval708.interval A s X (by
    intro a h; rw [Interval708.mem_seg,zero_add]; exact ha a h)
  refine ⟨B.image f,image_subset_iff.mpr (fun b h => mem b (hb h)),?_,?_⟩
  · rwa [card_image_of_injective _ inj]
  · rw [prod_image inj.injOn,← Int.natAbs_dvd_natAbs,Int.natAbs_prod,Int.natAbs_prod]
    simpa only [Int.natAbs_natCast,absf] using dvd

/-- The strict epsilon bound for every positive n. -/
theorem erdos708_eps (ε : ℝ) (he : 0 < ε) (n : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, (k:ℝ) < (2+ε)*n ∧
      ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → ∀ m : ℕ, 1 ≤ m →
      ∃ B ⊆ Ico m (m + A.sup id), B.card ≤ k ∧ (∏ a ∈ A, a) ∣ (∏ b ∈ B, b) := by
  refine ⟨2*n,?_,erdos708 n⟩
  push_cast
  exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ he) (by exact_mod_cast hn)

/- The two targets and the at-most convention of Formal Conjectures
PR 8104, expressed directly in Mathlib. -/
namespace Erdos708
open Filter

def window (s x : ℕ) := Icc (s+1) (s+x)

def HasProductCover (A : Finset ℕ) (s k : ℕ) : Prop :=
  ∃ B ⊆ window s (A.sup id), B.card ≤ k ∧ (∏ x ∈ A, x) ∣ (∏ x ∈ B, x)

def HasCoveringSize (n k : ℕ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → ∀ s, HasProductCover A s k

noncomputable def g (n : ℕ) := sInf {k : ℕ | HasCoveringSize n k}

theorem sufficient (n : ℕ) : HasCoveringSize n (2*n) := by
  intro A hA lo s
  obtain ⟨B,hB,hc,hd⟩ := erdos708 n A hA lo (s+1) (by omega)
  refine ⟨B,?_,hc,hd⟩
  intro b hb
  have := mem_Ico.mp (hB hb)
  exact mem_Icc.mpr (by omega)

/-- The infimum is attained, even at n = 0. -/
theorem attained (n : ℕ) : HasCoveringSize n (g n) :=
  Nat.sInf_mem (s:={k : ℕ | HasCoveringSize n k}) ⟨2*n,sufficient n⟩

theorem erdos_708.variants.two_n : ∀ n : ℕ, g n ≤ 2*n :=
  fun n => Nat.sInf_le (s:={k : ℕ | HasCoveringSize n k}) (sufficient n)

theorem erdos_708 : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (g n : ℝ) ≤ (2+ε)*(n : ℝ) := by
  intro ε he
  apply Eventually.of_forall
  intro n
  calc
    (g n : ℝ) ≤ 2*(n : ℝ) := by exact_mod_cast erdos_708.variants.two_n n
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) (Nat.cast_nonneg _)

end Erdos708
