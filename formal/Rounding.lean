module

public import Dual

/-! Rounding by induction on the free sites. Positive residual demands
are integers. Only those rows need to be preserved by a perturbation. -/
@[expose] public section
namespace Interval708
open Finset Erdos708.FractionalRounding
noncomputable section

def charge (P : Finset ℕ) (z : ℕ → ℝ) := ∑ p ∈ P, (1-z p)

private theorem few_cost (P I R : Finset ℕ) (v : ℕ → ℕ → ℕ) (z y : ℕ → ℝ)
    (sub : R ⊆ P) (few : I.card ≤ R.card)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) (hy : ∀ i ∈ I, 0 ≤ y i)
    (unit : ∀ i ∈ I, ∑ p ∈ P, z p * v i p ≤ 1)
    (pay : ∀ p ∈ R, 1 ≤ ∑ i ∈ I, y i * v i p) :
    (I.card : ℝ) ≤ (∑ i ∈ I, y i) + charge P z := by
  have mass : (∑ p ∈ R, z p) ≤ ∑ i ∈ I, y i := calc
    _ ≤ ∑ p ∈ R, z p * (∑ i ∈ I, y i * v i p) :=
      sum_le_sum fun p hp => le_mul_of_one_le_right (hz p (sub hp)).1 (pay p hp)
    _ = ∑ i ∈ I, y i * (∑ p ∈ R, z p * v i p) := by
      simp only [mul_sum]
      rw [sum_comm]
      simp only [mul_left_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      apply mul_le_of_le_one_right (hy i hi)
      exact (sum_le_sum_of_subset_of_nonneg sub fun p hp _ =>
        mul_nonneg (hz p hp).1 (Nat.cast_nonneg _)).trans (unit i hi)
  have hc : ∑ p ∈ R, (1-z p) ≤ charge P z :=
    sum_le_sum_of_subset_of_nonneg sub fun p hp _ => sub_nonneg.mpr (hz p hp).2
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hc
  linarith [show (I.card:ℝ) ≤ R.card by exact_mod_cast few]

theorem round (P I : Finset ℕ) (v : ℕ → ℕ → ℕ) (z y : ℕ → ℝ) (d : ℕ → ℤ)
    (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1)
    (hy : ∀ i ∈ I, 0 ≤ y i ∧ y i ≤ 1)
    (unit : ∀ i ∈ I, y i ≠ 1 → (∑ p ∈ P, z p * v i p) ≤ 1)
    (pay : ∀ p ∈ P, (d p:ℝ) ≤ ∑ i ∈ I, y i * v i p) :
    ∃ B ⊆ I, (B.card:ℝ) ≤ (∑ i ∈ I, y i) + charge P z ∧
      ∀ p ∈ P, (d p:ℝ) ≤ ∑ i ∈ B, (v i p:ℝ) := by
  classical
  induction I using Finset.strongInductionOn generalizing y d with
  | _ I ih =>
    let R := P.filter (fun p => 0 < d p)
    by_cases small : (I.card:ℝ) ≤ (∑ i ∈ I, y i) + charge P z
    · exact ⟨I,Subset.rfl,small,fun p hp => (pay p hp).trans
        (sum_le_sum fun i hi => mul_le_of_le_one_left (Nat.cast_nonneg _) (hy i hi).2)⟩
    have pivot : ∃ w : ℕ → ℝ, (∀ i ∈ I, 0 ≤ w i ∧ w i ≤ 1) ∧
        (∀ i ∈ I, w i ≠ 1 → (∑ p ∈ P, z p * v i p) ≤ 1) ∧
        (∀ p ∈ P, (d p:ℝ) ≤ ∑ i ∈ I, w i * v i p) ∧
        (∑ i ∈ I, w i) ≤ (∑ i ∈ I, y i) ∧ ∃ i ∈ I, w i = 0 ∨ w i = 1 := by
      by_cases existsFull : ∃ i ∈ I, y i = 1
      · obtain ⟨i,hi,e⟩ := existsFull
        exact ⟨y,hy,unit,pay,le_rfl,i,hi,Or.inr e⟩
      have low (i) (hi : i ∈ I) := unit i hi (fun e => existsFull ⟨i,hi,e⟩)
      have many : R.card < I.card := by
        by_contra! h
        apply small
        apply few_cost P I R v z y (filter_subset ..) h hz (fun i hi => (hy i hi).1) low
        intro p hp
        obtain ⟨hm,hp⟩ := mem_filter.mp hp
        exact le_trans (by exact_mod_cast (show (1:ℤ) ≤ d p by omega)) (pay p hm)
      obtain ⟨g,ker,cost,nz⟩ := direction I R (fun i p => v i p) many
      obtain ⟨t,tp,box,k,hk,last⟩ := endpoint I y g hy nz
      refine ⟨fun i => y i+t*g i,box,fun i hi _ => low i hi,?_,?_,k,hk,last⟩
      · intro p hp
        by_cases act : p ∈ R
        · simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,ker p act,mul_zero,add_zero]
          exact pay p hp
        · have nonpos : d p ≤ 0 := le_of_not_gt (fun h => act (mem_filter.mpr ⟨hp,h⟩))
          exact le_trans (by exact_mod_cast nonpos : (d p:ℝ) ≤ 0)
            (sum_nonneg fun i hi => mul_nonneg (box i hi).1 (Nat.cast_nonneg _))
      · rw [sum_add_distrib,← mul_sum]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos tp cost)
    obtain ⟨w,box,wt,cov,cheap,k,hk,last⟩ := pivot
    have hbox := fun i (hi : i ∈ I.erase k) => box i (mem_of_mem_erase hi)
    have hwt := fun i (hi : i ∈ I.erase k) => wt i (mem_of_mem_erase hi)
    have split := sum_erase_add I w hk
    have row (p) (hp : p ∈ P) := (cov p hp).trans_eq
      (sum_erase_add I (fun i => w i * v i p) hk).symm
    rcases last with zero|one
    · obtain ⟨B,hB,hc,hp⟩ := ih (I.erase k) (erase_ssubset hk) w d hbox hwt
        (fun p hp => by simpa [zero] using row p hp)
      exact ⟨B,hB.trans (erase_subset ..),by linarith,hp⟩
    · let d' := fun p => d p - (v k p:ℤ)
      obtain ⟨B,hB,hc,hpay⟩ := ih (I.erase k) (erase_ssubset hk) w d' hbox hwt (by
        intro p hp
        have h := row p hp
        rw [one,one_mul] at h
        simpa [d'] using sub_le_iff_le_add.mpr h)
      have fresh : k ∉ B := fun h => notMem_erase _ _ (hB h)
      refine ⟨insert k B,insert_subset hk (hB.trans (erase_subset ..)),?_,?_⟩
      · rw [card_insert_of_notMem fresh,Nat.cast_add_one]; linarith
      · intro p hp
        rw [sum_insert fresh]
        have h := hpay p hp
        simp only [d',Int.cast_sub,Int.cast_natCast] at h
        linarith

end
end Interval708
