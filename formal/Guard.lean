module

public import Convolution
public import Paid
public import HalfSample
public import Closing

/-! A permanent inactive guard after each entry makes the coefficient
independent of which positions were skipped. This lets us work directly
with multisets, including repeated prime powers. -/
@[expose] public section
namespace Interval708
open Erdos708 HalfDivisorSieve HalfSieveCoefficients HalfRowCoefficients
  HalfCertificateCoefficients HalfSample HalfSampleRows HalfSampleCertificate
  ExactDistinctHinge
noncomputable section

def pack : List ℕ → List Entry
  | [] => []
  | q :: l => (q,true) :: (q,false) :: pack l

private def Stable (f : List Entry → ℝ) : Prop :=
  ∀ (l : List Entry) (p q : ℕ) (r : List Entry), q ≤ p →
    f (l ++ (p,false) :: (q,false) :: r) = f (l ++ (p,false) :: r)

private theorem guard_coef (l : List Entry) (p q : ℕ) (r : List Entry) (h : q ≤ p)
    (d X : ℕ) : coef (l ++ (p,false) :: (q,false) :: r) d X =
    coef (l ++ (p,false) :: r) d X := by
  induction l generalizing d with
  | nil =>
    by_cases hp : d*p ≤ X
    · simp [coef,hp,(Nat.mul_le_mul_left d h).trans hp]
    · simp [coef,hp]
  | cons a l ih =>
    obtain ⟨a,b⟩ := a
    cases b <;> simp [coef,ih]

private theorem guard_sample (z : ℕ → ℝ) (l : List Entry) (p q : ℕ) (r : List Entry)
    (h : q ≤ p) (f : ℕ → ℝ → List Entry → ℝ)
    (hf : ∀ d s, Stable (f d s)) :
    sample z (l ++ (p,false) :: (q,false) :: r) f =
    sample z (l ++ (p,false) :: r) f := by
  induction l generalizing f with
  | nil =>
    simp only [List.nil_append,sample]
    congr 1
    funext d s m
    exact hf d s [] p q m h
  | cons a l ih =>
    obtain ⟨a,b⟩ := a
    cases b <;> simp only [List.cons_append,sample]
    · exact ih _ (fun d s t => hf d s ((a,false)::t))
    · rw [ih _ (fun d s t => hf d s ((a,true)::t)), ih _ (fun d s => hf (a*d) (z a+s))]

private theorem guard_row (z : ℕ → ℝ) (D X : ℕ) (g : ℝ → ℝ) :
    Stable (fun m => rowCoeff z m D X g) := by
  intro l p q r h
  apply guard_sample z l p q r h
  intro d s t u v w le
  dsimp only
  rw [guard_coef t u v w le]

private theorem guard_pivot (z : ℕ → ℝ) (v : ℝ) (P X : ℕ) :
    Stable (pivotCoeff z v P X) := by
  intro l p q r h
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a,b⟩ := a
    cases b
    · exact ih
    · simp only [List.cons_append,pivotCoeff]
      exact congrArg (fun x : ℝ => x / 2) (guard_row z (P*a) X (mixed v (z a) (z P)) l p q r h)

private theorem guard_cert (z : ℕ → ℝ) (X : ℕ) :
    Stable (certCoeff z 1 X) := by
  intro l p q r h
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨a,b⟩ := a
    cases b
    · exact ih
    · exact guard_pivot z 1 a X l p q r h

private theorem expand_pack (l : List ℕ) (cap : ℕ) (hl : l.Pairwise (· ≥ ·))
    (le : ∀ p ∈ l, p ≤ cap) (f : List Entry → ℝ) (g : Test) (st : Stable f)
    (skip : ∀ q ≤ cap, ∀ xs, f ((q,false)::xs) = f xs)
    (eq : ∀ m : List ℕ, m.Pairwise (· ≥ ·) → (∀ p ∈ m, p ≤ cap) → f (pack m) = g m) :
    expand 1 (pack l) f = subsets g l := by
  induction l generalizing cap f g with
  | nil => simpa [pack,expand,subsets] using eq [] (by simp) (by simp)
  | cons a l ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hl
    have ac := le a (by simp)
    change expand _ _ _ = subsets g (a ::ₘ (l : Bag))
    simp only [pack,expand,one_mul,skip a ac,subsets_cons]
    rw [ih cap ht (fun p hp => le p (by simp [hp])) f g st skip eq]
    congr 1
    apply ih a ht ha
    · intro t p q r h
      exact st ((a,true)::(a,false)::t) p q r h
    · intro q h r
      exact st [(a,true)] a q r h
    · intro m hm hm'
      exact eq (a::m) (List.pairwise_cons.mpr ⟨hm',hm⟩) (by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ac
        · exact (hm' p hp).trans ac)

def coeff (z : ℕ → ℝ) (X : ℕ) (s : Bag) :=
  certCoeff z 1 X (pack (s.sort (· ≥ ·)))

def Y (z : ℕ → ℝ) (s : Bag) := (s.map z).sum

private theorem pack_eq (l : List ℕ) (z : ℕ → ℝ) :
    hits (pack l) = l.prod ∧ prices z (pack l) = l.map z := by
  induction l with
  | nil => simp [pack,hits,prices]
  | cons p l ih => simp [pack,hits,prices,ih]

private theorem pack_ord (l : List ℕ) (cap : ℕ) (hl : l.Pairwise (· ≥ ·))
    (le : ∀ p ∈ l, 0 < p ∧ p ≤ cap) : ordered cap (pack l) := by
  induction l generalizing cap with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨pos,bd⟩ := le a (by simp)
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hl
    exact ⟨pos,bd,pos,le_rfl,ih a ht (fun p hp => ⟨(le p (by simp [hp])).1,ha p hp⟩)⟩

private theorem avg_eq (xs : List ℝ) (t : ℝ) :
    avg (hinge 1) xs t = Sample708.avg xs t := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => simp only [avg,Sample708.avg,ih]

private theorem upper (z : ℕ → ℝ) (X : ℕ) (xs : List Entry) (cap : ℕ)
    (ord : ordered cap xs) (hz : ∀ p, 0 ≤ z p ∧ z p ≤ 1) :
    cert z 1 X xs ≤ Closing708.H (prices z xs).sum - Closing708.D (prices z xs).sum / 2 := by
  have box : ∀ x ∈ prices z xs, 0 ≤ x ∧ x ≤ 1 := by
    clear ord
    induction xs with
    | nil => simp [prices]
    | cons a l ih =>
      obtain ⟨p,b⟩ := a
      cases b
      · exact ih
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hz p
        · exact ih _ hx
  have le : cert z 1 X xs ≤ 2 * avg (hinge 1) (prices z xs) 0 := by
    clear box
    induction xs generalizing cap with
    | nil => norm_num [cert,avg,prices,hinge]
    | cons a xs ih =>
      obtain ⟨p,b⟩ := a
      cases b
      · exact ih _ ord.2.2
      · have hh := pivot_le (z:=z) (fun q => (hz q).1) 1 p X ord.2.2
        simp only [marginal,avg_sub,avg_shift,zero_add] at hh
        simp only [cert,prices,avg,zero_add]
        linarith [ih _ ord.2.2]
  rw [avg_eq] at le
  exact le.trans (Sample708.target _ box)

private theorem pivot_out {z : ℕ → ℝ} {cap X p : ℕ} {xs : List Entry}
    (hz : ∀ a, 0 ≤ z a ∧ z a ≤ 1) (ord : ordered cap xs)
    (far : X < p * hits xs) : pivotCoeff z 1 p X xs = 0 := by
  induction xs generalizing cap with
  | nil => simp [pivotCoeff,marginal,hinge,sub_nonpos.mpr (hz p).2]
  | cons a xs ih =>
    obtain ⟨q,b⟩ := a
    cases b
    · exact ih ord.2.2 far
    · have hf : X < p*q*hits xs := by simpa [hits,Nat.mul_assoc] using far
      simp [pivotCoeff,rowCoeff_outside ord.2.2 hf]

private theorem outside {z : ℕ → ℝ} {cap X : ℕ} {xs : List Entry}
    (hz : ∀ a, 0 ≤ z a ∧ z a ≤ 1) (ord : ordered cap xs)
    (far : X < hits xs) : certCoeff z 1 X xs = 0 := by
  induction xs generalizing cap with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨q,b⟩ := a
    cases b
    · exact ih ord.2.2 far
    · exact pivot_out (p:=q) hz ord.2.2 far

theorem cert_bounds (z : ℕ → ℝ) (X : ℕ) (s : Bag) (hs : 0 < s.prod)
    (hz : ∀ p, 0 ≤ z p ∧ z p ≤ 1) :
    let F := subsets (coeff z X) s
    F ≤ Closing708.H (Y z s) - Closing708.D (Y z s) / 2 ∧
    (s.prod ≤ X → max (Y z s - 2) 0 + max (-coeff z X s) 0 ≤ F) ∧
    (X < s.prod → coeff z X s = 0) := by
  let l := s.sort (· ≥ ·)
  have eq : (l : Bag) = s := Multiset.sort_eq ..
  have hl : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort ..
  have bd (p) (hp : p ∈ l) : 0 < p ∧ p ≤ s.prod := by
    have hm : p ∈ s := eq ▸ (show p ∈ (l : Bag) from hp)
    have dvd := Multiset.dvd_prod hm
    exact ⟨Nat.pos_of_dvd_of_pos dvd hs,Nat.le_of_dvd hs dvd⟩
  have ho := pack_ord l s.prod hl bd
  have e := expand_pack l s.prod hl (fun p hp => (bd p hp).2) _ (coeff z X)
    (guard_cert z X) (fun _ _ _ => rfl) (by
      intro m h _
      simp only [coeff,Multiset.coe_sort,List.mergeSort_eq_self _ h])
  rw [cert_expands,eq] at e
  have hit : hits (pack l) = s.prod := by rw [(pack_eq l z).1,← Multiset.prod_coe,eq]
  have pay : (prices z (pack l)).sum = Y z s := by
    rw [(pack_eq l z).2,← Multiset.sum_coe,← Multiset.map_coe,eq]; rfl
  dsimp only
  rw [← e,← pay]
  refine ⟨upper z X _ _ ho hz,?_,?_⟩
  · intro h
    simpa only [hinge,one_add_one_eq_two,coeff,l] using reference_paid (z:=z) (fun p => (hz p).1)
      (v:=1) (by norm_num) le_rfl ho (hit.trans_le h)
  · intro h
    exact outside hz ho (h.trans_eq hit.symm)

end
end Interval708
