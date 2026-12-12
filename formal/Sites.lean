module

public import Matching

/-! Give the prime 2 request number 1. An odd prime p has requests p-1
and p. Each request number is at most the number of eligible sites. -/
@[expose] public section
namespace Interval708
open Finset
noncomputable section

structure Sites (E I : Finset ℕ) (a f g : ℕ → ℕ) : Prop where
  fi : Set.InjOn f E
  gi : Set.InjOn g (E.erase 2)
  dis : Disjoint (E.image f) ((E.erase 2).image g)
  first : ∀ p ∈ E, f p ∈ I ∧ a p / p ∣ f p
  second : ∀ p ∈ E.erase 2, g p ∈ I ∧ a p / p ∣ g p

private def primary (p : ℕ) := if p = 2 then 1 else p
private def secondary (p : ℕ) := p-1
private def owner (i : ℕ) := if i = 1 then 2 else if i%2 = 1 then i else i+1

private theorem index₁ {p : ℕ} (h : p.Prime) :
    0 < primary p ∧ primary p ≤ p ∧ owner (primary p) = p ∧ primary p % 2 = 1 := by
  have := h.eq_two_or_odd
  have := h.two_le
  unfold primary owner
  split_ifs <;> omega

private theorem index₂ {p : ℕ} (h : p.Prime) (ne : p ≠ 2) :
    0 < secondary p ∧ secondary p ≤ p ∧ owner (secondary p) = p ∧ secondary p % 2 = 0 := by
  have := h.eq_two_or_odd
  have := h.two_le
  unfold secondary owner
  split_ifs <;> omega

theorem sites (E : Finset ℕ) (a : ℕ → ℕ) (s X : ℕ)
    (edge : ∀ p ∈ E, p.Prime ∧ a p ∈ seg 0 X ∧ p ∣ a p) :
    ∃ f g, Sites E (seg s X) a f g := by
  let R := E.image primary ∪ (E.erase 2).image secondary
  have h₁ (p) (hp : p ∈ E) := index₁ (edge p hp).1
  have h₂ (p) (hp : p ∈ E.erase 2) :=
    index₂ (edge p (mem_of_mem_erase hp)).1 (mem_erase.mp hp).1
  have mem₁ (p) (hp : p ∈ E) : primary p ∈ R := mem_union_left _ (mem_image_of_mem _ hp)
  have mem₂ (p) (hp : p ∈ E.erase 2) : secondary p ∈ R := mem_union_right _ (mem_image_of_mem _ hp)
  have req (i) (hi : i ∈ R) : 0 < i ∧ i ≤ owner i ∧ owner i ∈ E := by
    rcases mem_union.mp hi with h|h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨pos,le,eq,_⟩ := h₁ p hp
      rw [eq]; exact ⟨pos,le,hp⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨pos,le,eq,_⟩ := h₂ p hp
      rw [eq]; exact ⟨pos,le,mem_of_mem_erase hp⟩
  let d := fun i => a (owner i) / owner i
  obtain ⟨b,inj,hb⟩ := match_on R (seg s X) (fun i j => d i ∣ j) (by
    intro D hD
    by_cases ne : D.Nonempty
    · let i := D.max' ne
      have hi : i ∈ D := max'_mem _ _
      obtain ⟨_,le,hm⟩ := req i (hD hi)
      obtain ⟨hp,ha,dvd⟩ := edge _ hm
      have pd : 0 < d i := Nat.div_pos (Nat.le_of_dvd (pos ha) dvd) hp.pos
      have cnt : D.card ≤ i := by
        have sub : D ⊆ Icc 1 i :=
          fun j hj => mem_Icc.mpr ⟨(req j (hD hj)).1,le_max' _ _ hj⟩
        simpa using card_le_card sub
      have room : owner i ≤ X / d i := by
        rw [Nat.le_div_iff_mul_le pd,Nat.mul_div_cancel' dvd]
        have := mem_seg.mp ha; omega
      refine ⟨(seg s X).filter (d i ∣ ·),filter_subset ..,
        cnt.trans (le.trans (room.trans (multiples ..))),?_⟩
      exact fun _ h => ⟨i,hi,(mem_filter.mp h).2⟩
    · exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp ne],by simp⟩)
  refine ⟨b ∘ primary,b ∘ secondary,?_,?_,?_,?_,?_⟩
  · intro p hp q hq h
    have e := congrArg owner (inj (mem₁ p hp) (mem₁ q hq) h)
    rwa [(h₁ p hp).2.2.1,(h₁ q hq).2.2.1] at e
  · intro p hp q hq h
    have e := congrArg owner (inj (mem₂ p hp) (mem₂ q hq) h)
    rwa [(h₂ p hp).2.2.1,(h₂ q hq).2.2.1] at e
  · apply disjoint_left.mpr
    intro x h k
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨q,hq,e⟩ := mem_image.mp k
    have eq := inj (mem₂ q hq) (mem₁ p hp) e
    have := (h₁ p hp).2.2.2
    have := (h₂ q hq).2.2.2
    omega
  · intro p hp
    simpa only [d,(h₁ p hp).2.2.1,Function.comp_apply] using hb _ (mem₁ p hp)
  · intro p hp
    simpa only [d,(h₂ p hp).2.2.1,Function.comp_apply] using hb _ (mem₂ p hp)

end
end Interval708
