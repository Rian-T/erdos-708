module

public import Cycles

/-! The submultiset transform becomes ordinary divisor summation after
averaging. Equal entries retain their binomial multiplicities. -/
@[expose] public section
namespace Interval708
open Finset
noncomputable section

def subsets (f : Test) (s : Bag) : ℝ := (s.powerset.map f).sum

@[simp] theorem subsets_cons (f : Test) (a : ℕ) (s : Bag) :
    subsets f (a ::ₘ s) = subsets f s + subsets (push a f) s := by
  simp [subsets,Multiset.powerset_cons,Multiset.map_add,Multiset.map_map]
  rfl

private theorem selectSum (n a : ℕ) (hn : 0 < n) (ha : a ∣ n) (g : ℕ → ℝ) :
    (∑ d ∈ (n/a).divisors, g d) =
      ∑ d ∈ n.divisors, if a ∣ n/d then g d else 0 := by
  rw [← sum_filter]
  have pos := Nat.div_pos (Nat.le_of_dvd hn ha) (Nat.pos_of_dvd_of_pos ha hn)
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [mem_filter,Nat.mem_divisors,ne_eq, pos.ne',hn.ne',not_false_eq_true,and_true,Nat.dvd_div_iff_mul_dvd ha]
  exact ⟨fun h => ⟨dvd_of_mul_left_dvd h,
    (Nat.dvd_div_iff_mul_dvd (dvd_of_mul_left_dvd h)).mpr (by rwa [mul_comm])⟩,
    fun h => by rw [mul_comm]; exact (Nat.dvd_div_iff_mul_dvd h.1).mp h.2⟩

private theorem insertSum (n a : ℕ) (hn : 0 < n) (ha : a ∣ n) (g : ℕ → ℝ) :
    (∑ d ∈ (n/a).divisors, g d) =
      ∑ d ∈ n.divisors, if a ∣ d then g (d/a) else 0 := by
  rw [← sum_filter]
  have ap := Nat.pos_of_dvd_of_pos ha hn
  have pos := Nat.div_pos (Nat.le_of_dvd hn ha) ap
  apply sum_bij' (fun d _ => a*d) (fun d _ => d/a)
  · intro d hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Nat.dvd_div_iff_mul_dvd ha).mp (Nat.mem_divisors.mp hd).1,hn.ne'⟩,dvd_mul_right ..⟩
  · intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd ha).mpr
      (by rw [Nat.mul_div_cancel' h]; exact (Nat.mem_divisors.mp hd).1),pos.ne'⟩
  · intro d _; exact Nat.mul_div_cancel_left d ap
  · intro d hd; exact Nat.mul_div_cancel' (mem_filter.mp hd).2
  · intro d _; rw [Nat.mul_div_cancel_left _ ap]

private theorem restrictRange (m x p : ℕ) (hx : 0 < x) (hp : p.Prime)
    (le : x.factorization p ≤ m) (g : ℕ → ℝ) :
    (∑ i ∈ range m, if p^(i+1) ∣ x then g i else 0) =
      ∑ i ∈ range (x.factorization p), g i := by
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [mem_filter,mem_range,hp.pow_dvd_iff_le_factorization hx.ne']
  omega

theorem E_split {n : ℕ} (hn : 0 < n) (f : Test) :
    E n (subsets f) = ∑ d ∈ n.divisors, E d f := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases h : 1 < n
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime h.ne'
      have hd : p ∣ n := Nat.minFac_dvd n
      apply mul_left_cancel₀ (facpos hn hp hd).ne'
      rw [E_prime hn hp hd, mul_sum]
      let e := n.factorization p
      let F := fun i d : ℕ =>
        (if p^(i+1) ∣ n/d then E d f else 0) +
        (if p^(i+1) ∣ d then E (d/p^(i+1)) (push (p^(i+1)) f) else 0)
      trans ∑ i ∈ range e, ∑ d ∈ n.divisors, F i d
      · apply sum_congr rfl
        intro i hi
        obtain ⟨dvd,pos,lt⟩ := part hn hp hi
        have eq : push (p^(i+1)) (subsets f) =
            fun s => subsets f s + subsets (push (p^(i+1)) f) s := funext (subsets_cons f _)
        rw [eq,E_add pos,ih _ lt pos,ih _ lt pos,selectSum n _ hn dvd,
          insertSum n _ hn dvd]
        exact (sum_add_distrib ..).symm
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd'
      have dvd := (Nat.mem_divisors.mp hd').1
      have dp := Nat.pos_of_mem_divisors hd'
      have pos := Nat.div_pos (Nat.le_of_dvd hn dvd) dp
      have le := (Nat.factorization_le_iff_dvd dp.ne' hn.ne').mpr dvd p
      have eq : (n/d).factorization p + d.factorization p = e := by
        rw [Nat.factorization_div dvd,Finsupp.tsub_apply,Nat.sub_add_cancel le]
      dsimp only [F]
      rw [sum_add_distrib,restrictRange e (n/d) p pos hp (by omega) (fun _ => E d f),
        restrictRange e d p dp hp le, sum_const,card_range,nsmul_eq_mul]
      have take : (∑ i ∈ range (d.factorization p),
          E (d/p^(i+1)) (push (p^(i+1)) f)) = (d.factorization p : ℝ) * E d f := by
        by_cases dv : p ∣ d
        · exact (E_prime dp hp dv f).symm
        · have lo := mt (hp.dvd_iff_one_le_factorization dp.ne').mpr dv
          simp [show d.factorization p = 0 by omega]
      rw [take,← add_mul,← Nat.cast_add,eq]
    · simp [show n = 1 by omega,subsets]

end
end Interval708
