module

public import Growth
public import Mathlib.Combinatorics.Hall.Finite

/-! Hall's theorem on the two sides of a set of maximum deficiency. -/
@[expose] public section
namespace Interval708
open Finset
noncomputable section

theorem match_on {α : Type} [DecidableEq α] (A B : Finset α) (R : α → α → Prop)
    (hall : ∀ D ⊆ A, ∃ U ⊆ B, D.card ≤ U.card ∧ ∀ u ∈ U, ∃ d ∈ D, R d u) :
    ∃ f : α → α, Set.InjOn f A ∧ ∀ a ∈ A, f a ∈ B ∧ R a (f a) := by
  classical
  let t := fun a : A => B.filter (R a)
  have cond : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    obtain ⟨U,hU,le,h⟩ := hall (s.image Subtype.val) (by
      intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact a.property)
    rw [card_image_of_injective _ Subtype.val_injective] at le
    apply le.trans
    apply card_le_card
    intro u hu
    obtain ⟨d,hd,hr⟩ := h u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hU hu,hr⟩⟩
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp cond
  let g := fun a => if h : a ∈ A then f ⟨a,h⟩ else a
  have eq (a) (ha : a ∈ A) : g a = f ⟨a,ha⟩ := by simp [g,ha]
  refine ⟨g,?_,?_⟩
  · intro a ha b hb he
    rw [eq a ha,eq b hb] at he
    exact congrArg Subtype.val (inj he)
  · intro a ha
    rw [eq a ha]
    exact mem_filter.mp (hf _)

def nbr (A U : Finset ℕ) := A.filter (fun a => ∃ p ∈ U, p ∣ a)

structure Split (M A P Q : Finset ℕ) (a : ℕ → ℕ) : Prop where
  apart : Disjoint P Q
  sub : P ∪ Q ⊆ M
  inj : Set.InjOn a ↑(P ∪ Q)
  edge : ∀ p ∈ P ∪ Q, a p ∈ A ∧ p ∣ a p
  rest : ∀ p ∈ M, p ∉ P → ∀ x ∈ A, p ∣ x → x ∈ Q.image a

theorem split_primes (M A : Finset ℕ) : ∃ P Q a, Split M A P Q a := by
  classical
  obtain ⟨U,hu,best⟩ := M.powerset.exists_max_image (fun u => (u.card:ℤ)-(nbr A u).card)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have us := mem_powerset.mp hu
  let L := nbr A U
  let P := M \ U
  have ls : L ⊆ A := filter_subset ..
  have opt (V : Finset ℕ) (hV : V ⊆ M) :
      V.card + L.card ≤ U.card + (nbr A V).card := by
    have := best V (mem_powerset.mpr hV)
    dsimp [L]; omega
  obtain ⟨f,fi,hf⟩ := match_on P (A \ L) (· ∣ ·) (by
    intro D hD
    have sub : D ⊆ M := hD.trans sdiff_subset
    have dis : Disjoint D U := disjoint_left.mpr fun _ hd => (mem_sdiff.mp (hD hd)).2
    let V := nbr A (D ∪ U)
    have lv : L ⊆ V := by
      intro x hx
      obtain ⟨ha,p,hp,dvd⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨ha,p,mem_union_right D hp,dvd⟩
    refine ⟨V \ L,?_,?_,?_⟩
    · intro x hx
      obtain ⟨hv,hl⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨(mem_filter.mp hv).1,hl⟩
    · have h := opt (D ∪ U) (union_subset sub us)
      rw [card_union_of_disjoint dis] at h
      have := card_sdiff_add_card_eq_card lv
      change D.card + U.card + L.card ≤ U.card + V.card at h
      omega
    · intro x hx
      obtain ⟨hv,hl⟩ := mem_sdiff.mp hx
      obtain ⟨ha,p,hp,dvd⟩ := mem_filter.mp hv
      rcases mem_union.mp hp with h|h
      · exact ⟨p,h,dvd⟩
      · exact (hl (mem_filter.mpr ⟨ha,p,h,dvd⟩)).elim)
  obtain ⟨g,gi,hg⟩ := match_on L U (fun x p => p ∣ x) (by
    intro D hD
    let V := U.filter (fun p => ∃ x ∈ D, p ∣ x)
    have vs : V ⊆ U := filter_subset ..
    refine ⟨V,vs,?_,fun p hp => (mem_filter.mp hp).2⟩
    have small : nbr A (U \ V) ⊆ L \ D := by
      intro x hx
      obtain ⟨ha,p,hp,dvd⟩ := mem_filter.mp hx
      obtain ⟨hu,hv⟩ := mem_sdiff.mp hp
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,p,hu,dvd⟩,
        fun hd => hv (mem_filter.mpr ⟨hu,x,hd,dvd⟩)⟩
    have h := opt (U \ V) (sdiff_subset.trans us)
    have := card_le_card small
    have := card_sdiff_add_card_eq_card vs
    have := card_sdiff_add_card_eq_card hD
    omega)
  let Q := L.image g
  let a := fun p => if p ∈ P then f p else Function.invFunOn g L p
  have qu : Q ⊆ U := image_subset_iff.mpr (fun x hx => (hg x hx).1)
  have dis : Disjoint P Q := disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hp).2 (qu hq)
  have inv (x) (hx : x ∈ L) : a (g x) = x := by
    have miss : g x ∉ P := fun hp => (mem_sdiff.mp hp).2 (hg x hx).1
    simp only [a,ite_eq_right miss]
    exact gi.leftInvOn_invFunOn hx
  have left (p) (hp : p ∈ P) : a p ∈ A \ L ∧ p ∣ a p := by simpa [a,hp] using hf p hp
  have right (p) (hp : p ∈ Q) : a p ∈ L ∧ g (a p) = p ∧ p ∣ a p := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    rw [inv x hx]
    exact ⟨hx,rfl,(hg x hx).2⟩
  refine ⟨P,Q,a,dis,union_subset sdiff_subset (qu.trans us),?_,?_,?_⟩
  · intro p hp q hq e
    rcases mem_union.mp hp with h|h <;> rcases mem_union.mp hq with k|k
    · exact fi h k (by simpa [a,h,k] using e)
    · exact ((mem_sdiff.mp (left p h).1).2 (e.symm ▸ (right q k).1)).elim
    · exact ((mem_sdiff.mp (left q k).1).2 (e ▸ (right p h).1)).elim
    · exact (right p h).2.1.symm.trans ((congrArg g e).trans (right q k).2.1)
  · intro p hp
    rcases mem_union.mp hp with h|h
    · exact ⟨(mem_sdiff.mp (left p h).1).1,(left p h).2⟩
    · exact ⟨ls (right p h).1,(right p h).2.2⟩
  · intro p hp h x hx dvd
    have pu : p ∈ U := by_contra fun hu => h (mem_sdiff.mpr ⟨hp,hu⟩)
    have xl : x ∈ L := mem_filter.mpr ⟨hx,p,pu,dvd⟩
    exact mem_image.mpr ⟨g x,mem_image_of_mem _ xl,inv x xl⟩

end
end Interval708
