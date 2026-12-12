module

public import Repair
public import Rounding

/-! Force a set of sites by subtracting their integral contributions from
the demands. Duality is applied only on the remaining sites. -/
@[expose] public section
namespace Interval708
open Finset Closing708 Erdos708.CoverDuality
noncomputable section

theorem price_mass (P A : Finset ℕ) (z : ℕ → ℝ) :
    (∑ p ∈ P, z p * (mass A p:ℝ)) = ∑ a ∈ A, W P z a := by
  simp only [mass,Nat.cast_sum,mul_sum,W]
  rw [sum_comm]

def fee (w : ℕ → ℝ) (b : ℕ) := max (1-w b) 0

def value (w : ℕ → ℝ) (A I R : Finset ℕ) :=
  (∑ a ∈ A, w a) - (∑ b ∈ I, H (w b)) + ∑ b ∈ R, fee w b

theorem forced_cover (P A I R : Finset ℕ) (sub : R ⊆ I)
    (cap : ∀ p ∈ P, mass A p ≤ mass I p) :
    ∃ (B : Finset ℕ) (z : ℕ → ℝ), B ⊆ I ∧ R ⊆ B ∧
      (∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) ∧ (∀ p ∈ P, mass A p ≤ mass B p) ∧
      (B.card:ℝ) ≤ value (W P z) A I R + charge P z := by
  let d := fun p => (mass A p : ℤ) - mass R p
  let v := fun i p : ℕ => i.factorization p
  let J := I \ R
  have room (p) (hp : p ∈ P) : (d p:ℝ) ≤ ∑ i ∈ J, (v i p:ℝ) := by
    have eq : mass J p + mass R p = mass I p := sum_sdiff sub
    have h := (cap p hp).trans_eq eq.symm
    simp only [d,Int.cast_sub,Int.cast_natCast,sub_le_iff_le_add]
    exact_mod_cast h
  obtain ⟨y,hy,z,hz,pay,unit,dual⟩ := cover P J (fun p => (d p:ℝ)) v room
  have boxz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1 := fun p _ => ⟨hz.1 p,hz.2 p⟩
  obtain ⟨U,hu,hc,hit⟩ := round P J v z y d boxz (fun i _ => ⟨hy.1 i,hy.2 i⟩) unit pay
  have dis : Disjoint U R := disjoint_left.mpr fun _ h => (mem_sdiff.mp (hu h)).2
  refine ⟨U ∪ R,z,union_subset (hu.trans sdiff_subset) sub,subset_union_right,boxz,?_,?_⟩
  · intro p hp
    have h := hit p hp
    simp only [d,Int.cast_sub,Int.cast_natCast,sub_le_iff_le_add] at h
    unfold mass
    rw [sum_union dis]
    exact_mod_cast h
  · let w := W P z
    have eq : (∑ p ∈ P, z p*(d p:ℝ)) = (∑ a ∈ A,w a) - ∑ b ∈ R,w b := by
      simp only [d,Int.cast_sub,Int.cast_natCast,mul_sub,sum_sub_distrib,price_mass,w]
    change (∑ j ∈ J, y j) = (∑ p ∈ P,z p*(d p:ℝ)) - ∑ j ∈ J,H (w j) at dual
    rw [eq] at dual
    have bill : (R.card:ℝ) - ∑ b ∈ R, w b =
        (∑ b ∈ R, fee w b) - ∑ b ∈ R, H (w b) := by
      rw [← sum_sub_distrib,show (R.card:ℝ) = ∑ _ ∈ R, (1:ℝ) by simp,← sum_sub_distrib]
      apply sum_congr rfl
      intro b _
      unfold fee H; grind
    have split : (∑ j ∈ J, H (w j)) + ∑ b ∈ R, H (w b) = ∑ b ∈ I, H (w b) := sum_sdiff sub
    rw [card_union_of_disjoint dis,Nat.cast_add]
    change _ ≤ value w A I R + _
    unfold value
    linarith

theorem W_mono {w : ℕ → ℝ} (hw : Cost w) {a b : ℕ} (hb : 0 < b) (dvd : a ∣ b) :
    w a ≤ w b := by
  have e := hw.mul a (b/a) (Nat.pos_of_dvd_of_pos dvd hb) (cofactor_pos hb dvd)
  rw [Nat.mul_div_cancel' dvd] at e
  linarith [hw.nn (b/a)]

theorem estimate {s X : ℕ} {P Q A : Finset ℕ} {a f g : ℕ → ℕ}
    (ha : A ⊆ seg 0 X) (sp : Split (primes X) A P Q a)
    (st : Sites (P ∪ Q) (seg s X) a f g)
    (z : ℕ → ℝ) (hz : ∀ p ∈ P, 0 ≤ z p ∧ z p ≤ 1) :
    value (W P z) A (seg s X) (Q.image f) ≤ 2*A.card - Q.card - charge P z + 1/2 := by
  let w := W P z
  have hw : Cost w := costW P z (fun p hp => (hz p hp).1)
  let t := fun p => T w (a p/p)
  have cp (p) (hp : p ∈ P ∪ Q) : 0 < a p / p :=
    cofactor_pos (pos (ha (sp.edge p hp).1)) (sp.edge p hp).2
  have shared (p) (hp : p ∈ P ∪ Q) : 1-w p ≤ S w (a p) + t p := by
    have h := one_factor hw (cp p hp) (prime (sp.sub hp))
    rw [Nat.mul_div_cancel' (sp.edge p hp).2] at h
    exact h
  apply budget P Q A (seg s X) 2 a f g (S w) (T w) t z (fee w) _
    ((∑ x ∈ A, w x) - ∑ b ∈ seg s X, H (w b))
    sp.apart sp.inj (image_subset_iff.mpr fun p hp => (sp.edge p hp).1)
    st.fi (image_subset_iff.mpr fun p hp => (st.first p hp).1)
    st.gi (image_subset_iff.mpr fun p hp => (st.second p hp).1) st.dis
    (fun _ hx => S_nn w (pos (ha hx))) (fun _ hb => T_nn w (pos hb))
    (fun p hp => T_le w (cp p hp))
    (fun p hp => T_dvd hw (pos (st.first p hp).1) (st.first p hp).2)
    (fun p hp => T_dvd hw (pos (st.second p hp).1) (st.second p hp).2)
    _ _ (comparison hw A s X ha) rfl
  · intro p hp
    have h := mem_union_left Q hp
    have he : w p = z p := (W_prime P z (prime (sp.sub h))).trans (ite_eq_left hp)
    rw [← he]
    exact shared p h
  · intro p hp
    have h := mem_union_right P hp
    have miss : p ∉ P := fun hm => disjoint_left.mp sp.apart hm hp
    have he : w p = 0 := (W_prime P z (prime (sp.sub h))).trans (ite_eq_right miss)
    have h₁ := shared p h
    rw [he,sub_zero] at h₁
    apply forced _ _ (w (a p)) (w (f p)) (S_floor hw (pos (ha (sp.edge p h).1)))
      (T_nn w (cp p h)) h₁
    have e := hw.mul p (a p/p) (prime (sp.sub h)).pos (cp p h)
    rw [Nat.mul_div_cancel' (sp.edge p h).2,he,zero_add] at e
    rw [e]
    exact W_mono hw (pos (st.first p h).1) (st.first p h).2

end
end Interval708
