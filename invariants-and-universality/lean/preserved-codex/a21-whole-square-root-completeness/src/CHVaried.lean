import CHPeriods

/-! Accumulate local period bounds after independent translations of
the cell indices. Local high symbols may have unrelated encodings. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

variable {s N t : ℕ}

theorem varied (hs : 8 ≤ s) (ht : 0 < t)
    (r q : ℕ → Fin N) (x y : ℕ → ℕ) (m : ℕ)
    (hx : StrictMonoOn x (Set.Iic m)) (hy : StrictMonoOn y (Set.Iic m))
    (he : ∀ i < m, x i/span s N t = x (i+1)/span s N t →
      y i/span s N t = y (i+1)/span s N t →
      (stream s t r (x i) = stream s t r (x (i+1)) ↔
        stream s t q (y i) = stream s t q (y (i+1))))
    (hd : ∀ i ≤ m, r (x i / span s N t) ≠ q (y i / span s N t)) :
    s*(m+1) ≤ x m+y m+span s N t*(x m/span s N t+y m/span s N t+1) := by
  let L := span s N t
  have hp : 0 < L := Nat.mul_pos (pow_pos (by omega) _) ht
  apply Slide.accumulate hp x y m
    (fun i hi => hx (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr hi) (Nat.lt_succ_self i))
    (fun i hi => hy (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr hi) (Nat.lt_succ_self i))
  intro a b ha hb hx' hy'
  have aux (z : ℕ → ℕ) (hz : StrictMonoOn z (Set.Iic m)) (hz' : z a/L = z b/L)
      (i : ℕ) (hi : i ≤ b-a) : z (a+i)/L = z a/L := by
    have h₁ : z a ≤ z (a+i) := hz.monotoneOn (by exact ha.trans hb)
      (show a+i ≤ m by omega) (Nat.le_add_right _ _)
    have h₂ : z (a+i) ≤ z b := hz.monotoneOn (show a+i ≤ m by omega) hb (by omega)
    exact le_antisymm ((Nat.div_le_div_right h₂).trans_eq hz'.symm) (Nat.div_le_div_right h₁)
  have inc (z : ℕ → ℕ) (hz : StrictMonoOn z (Set.Iic m)) (hz' : z a/L = z b/L)
      (i : ℕ) (hi : i < b-a) : z (a+i)%L < z (a+(i+1))%L := by
    have h := hz (show a+i ≤ m by omega) (show a+(i+1) ≤ m by omega) (by omega)
    have u := Nat.mod_add_div (z (a+i)) L
    have v := Nat.mod_add_div (z (a+(i+1))) L
    rw [aux z hz hz' i hi.le] at u
    rw [aux z hz hz' (i+1) hi] at v
    omega
  have hh := cell_rate ht hs _ _ (hd a (ha.trans hb))
    (fun i => x (a+i)%L) (fun i => y (a+i)%L) (b-a) (inc x hx hx') (inc y hy hy')
    (by
      intro i hi
      have h := he (a+i) (by omega)
        ((aux x hx hx' i hi.le).trans (aux x hx hx' (i+1) hi).symm)
        ((aux y hy hy' i hi.le).trans (aux y hy hy' (i+1) hi).symm)
      rw [Nat.add_assoc] at h
      unfold stream at h
      rw [aux x hx hx' i hi.le,aux y hy hy' i hi.le,
        aux x hx hx' (i+1) hi,aux y hy hy' (i+1) hi] at h
      exact h)
  rw [Nat.add_zero,Nat.add_sub_of_le ha] at hh
  have h₁ := Nat.mod_add_div (x a) L
  have h₂ := Nat.mod_add_div (y a) L
  rw [hx'] at h₁
  rw [hy'] at h₂
  change s*(b-a+1)+x a+y a ≤ x b+y b+L
  change s*(b-a+1)+x a%L+y a%L ≤ x b%L+y b%L+L at hh
  have := Nat.mod_add_div (x b) L
  have := Nat.mod_add_div (y b) L
  omega

end ToralAbC.Nested.Channel
