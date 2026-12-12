module

public import Sites
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Tactic.Choose

/-! Products of full intervals and repair of the reserved primes. -/
@[expose] public section
namespace Interval708
open Finset
noncomputable section

def mass (A : Finset ℕ) (p : ℕ) := ∑ a ∈ A, a.factorization p

def primes (X : ℕ) := (range (X+1)).filter Nat.Prime

theorem prime {p X : ℕ} (h : p ∈ primes X) : p.Prime := (mem_filter.mp h).2

variable {A B P Q : Finset ℕ} {a f g : ℕ → ℕ} {s X : ℕ}

theorem mass_mono (h : A ⊆ B) (p : ℕ) : mass A p ≤ mass B p :=
  sum_le_sum_of_subset h

theorem prod_seg (s X : ℕ) :
    (∏ b ∈ seg s X, b) = (s+1).ascFactorial X := by
  rw [Nat.ascFactorial_eq_prod_range]
  symm
  apply prod_bij' (fun k _ => s+1+k) (fun b _ => b-(s+1))
  · intro k hk; rw [mem_seg]; have := mem_range.mp hk; omega
  · intro b hb; have := mem_seg.mp hb; rw [mem_range]; omega
  · intro k _; omega
  · intro b hb; have := mem_seg.mp hb; omega
  · intros; rfl

theorem prod_iff (ha : A ⊆ seg 0 X) (hb : B ⊆ seg s X) :
    (∏ a ∈ A, a) ∣ (∏ b ∈ B, b) ↔ ∀ p ∈ primes X, mass A p ≤ mass B p := by
  have pa : ∀ a ∈ A, 0 < a := fun _ h => pos (ha h)
  have pb : ∀ b ∈ B, 0 < b := fun _ h => pos (hb h)
  rw [← Nat.factorization_le_iff_dvd (prod_pos pa).ne' (prod_pos pb).ne',Finsupp.le_def]
  simp only [Nat.factorization_prod_apply (fun x h => (pa x h).ne'),
    Nat.factorization_prod_apply (fun x h => (pb x h).ne')]
  constructor
  · exact fun h p _ => h p
  · intro h p
    by_cases hp : p ∈ primes X
    · exact h p hp
    · rw [sum_eq_zero]
      · exact Nat.zero_le _
      · intro x hx
        by_cases pr : p.Prime
        · apply Nat.factorization_eq_zero_of_not_dvd
          intro dvd
          have := Nat.le_of_dvd (pa x hx) dvd
          have := mem_seg.mp (ha hx)
          exact hp (mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩)
        · exact Nat.factorization_eq_zero_of_not_prime _ pr

theorem capacity (ha : A ⊆ seg 0 X) (s : ℕ) :
    ∀ p ∈ primes X, mass A p ≤ mass (seg s X) p := by
  apply (prod_iff ha (s:=s) Subset.rfl).mp
  apply (prod_dvd_prod_of_subset A (seg 0 X) id ha).trans
  change (∏ a ∈ seg 0 X, a) ∣ _
  rw [prod_seg,prod_seg,Nat.one_ascFactorial]
  exact Nat.factorial_dvd_ascFactorial ..

theorem cofactor_pos {x p : ℕ} (hx : 0 < x) (h : p ∣ x) : 0 < x / p :=
  Nat.div_pos (Nat.le_of_dvd hx h) (Nat.pos_of_dvd_of_pos h hx)

private theorem spare (h : B ⊆ seg s X) (p : ℕ) (need : mass B p < mass (seg s X) p) :
    ∃ b ∈ seg s X, mass B p < mass (insert b B) p := by
  by_contra! no
  have eq : mass B p = mass (seg s X) p := by
    apply sum_subset h
    intro b hb miss
    have le := no b hb
    unfold mass at le
    rw [sum_insert miss] at le
    omega
  exact need.ne eq

theorem repair (ha : A ⊆ seg 0 X) (sp : Split (primes X) A P Q a)
    (st : Sites (P ∪ Q) (seg s X) a f g)
    (hb : B ⊆ seg s X) (inc : Q.image f ⊆ B)
    (cover : ∀ p ∈ P, mass A p ≤ mass B p) :
    ∃ U ⊆ seg s X, U.card ≤ B.card + Q.card ∧ (∏ x ∈ A, x) ∣ (∏ x ∈ U, x) := by
  have sub : Q ⊆ P ∪ Q := subset_union_right
  have loss (p) (hp : p ∈ primes X) :
      mass A p ≤ mass B p + if p ∈ Q then 1 else 0 := by
    by_cases left : p ∈ P
    · exact (cover p left).trans (Nat.le_add_right ..)
    have src : mass (Q.image a) p = mass A p := by
      apply sum_subset
      · exact image_subset_iff.mpr fun q hq => (sp.edge q (sub hq)).1
      · intro x hx miss
        exact Nat.factorization_eq_zero_of_not_dvd fun dvd => miss (sp.rest p hp left x hx dvd)
    rw [← src]
    apply le_trans _ (Nat.add_le_add_right (mass_mono inc p) _)
    unfold mass
    rw [sum_image (sp.inj.mono (show (↑Q : Set ℕ) ⊆ ↑(P ∪ Q) from fun _ h => sub h)),
      sum_image (st.fi.mono (show (↑Q : Set ℕ) ⊆ ↑(P ∪ Q) from fun _ h => sub h)),
      ← sum_ite_eq' Q p (fun _ => 1),← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    have h := sub hq
    obtain ⟨ax,dvd⟩ := sp.edge q h
    obtain ⟨fy,div⟩ := st.first q h
    have le := (Nat.factorization_le_iff_dvd
      (cofactor_pos (pos (ha ax)) dvd).ne' (pos fy).ne').mpr div p
    rw [Nat.factorization_div dvd,Finsupp.tsub_apply,(prime (sp.sub h)).factorization,
      Finsupp.single_apply] at le
    split_ifs at * <;> omega
  have fixone (p) (hp : p ∈ Q) : ∃ b ∈ seg s X, mass A p ≤ mass (insert b B) p := by
    have h := sp.sub (sub hp)
    by_cases enough : mass A p ≤ mass B p
    · exact ⟨f p,(st.first _ (sub hp)).1,enough.trans (mass_mono (subset_insert ..) _)⟩
    obtain ⟨b,hm,gt⟩ := spare hb p ((lt_of_not_ge enough).trans_le (capacity ha s p h))
    have := loss p h
    rw [ite_eq_left hp] at this
    exact ⟨b,hm,by omega⟩
  choose! u hu pay using fixone
  have within := union_subset hb (image_subset_iff.mpr hu)
  refine ⟨B ∪ Q.image u,within,(card_union_le ..).trans (Nat.add_le_add_left card_image_le _),
    (prod_iff ha within).mpr ?_⟩
  intro p hp
  by_cases pq : p ∈ Q
  · exact (pay p pq).trans (mass_mono (insert_subset (mem_union_right B (mem_image_of_mem u pq))
      subset_union_left) _)
  · have := loss p hp
    rw [ite_eq_right pq,add_zero] at this
    exact this.trans (mass_mono subset_union_left _)

end
end Interval708
