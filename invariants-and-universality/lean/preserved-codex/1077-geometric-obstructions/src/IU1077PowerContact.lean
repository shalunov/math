import IU1077MoveAcross
set_option autoImplicit false
namespace IU1077.Graded.Parameters
open Presentation Graded Function Subgroup
variable (P : Parameters)

theorem common_period {k : ℕ} {i j : P.Label} (hi : P.rank i = k+1)
    (hj : P.rank j = k+1) {u v : P.G k} (h : u = v)
    (he : u*value (P.q k) i.val.1 = v*value (P.q k) j.val.1) :
    i.val.1 = j.val.1 := by
  rw [h] at he
  have e := mul_left_cancel he
  apply period_unique (P.q k) (P.new_key hi).1 (P.new_key hj).1
  rw [e]
  exact Or.inl (.refl _)

theorem pure_contact {k : ℕ} {i j : P.Label} (hi : P.rank i = k+1)
    (hj : P.rank j = k+1) (hs : i.val.2 = none) (ht : j.val.2 = none)
    {s : Bool} {u v : F₂} {a b w : Disk P.Label} {m n : ℤ}
    (hl : ∀ c ∈ w, P.rank c.idx ≤ k)
    (h : P.q k u * value (P.q k) i.val.1 ^ m = P.q k v * value (P.q k) j.val.1 ^ n)
    (he : P.q k u * value (P.q k) i.val.1 ^ (m+1) =
      P.q k v * value (P.q k) j.val.1 ^ (n+1)) :
    GradedPair P.relator P.rank
      (a ++ (⟨i,s,u⟩ : Cell P.Label) :: (w ++ ⟨j,!s,v⟩ :: b)) := by
  rw [zpow_add,zpow_add,zpow_one,zpow_one,← mul_assoc,← mul_assoc] at he
  have ha := P.common_period hi hj h he
  have hij : i = j := Subtype.ext (Prod.ext ha (hs.trans ht.symm))
  subst j
  apply P.across (z := spell i.val.1 ^ (m-n)) hi
  · have hr : P.relator i = spell i.val.1 ^ P.p.val := by
      change P.relation i.val = _
      rw [show i.val = (i.val.1,none) from Prod.ext rfl hs]
      exact P.first_word _
    rw [hr]
    exact (((Commute.refl _).zpow_left _).pow_right _)
  rw [map_mul,map_mul,P.transparent hl,one_mul,map_zpow,zpow_sub,← mul_assoc]
  change P.q k u * (value (P.q k) i.val.1)^m * _ = _
  rw [h,mul_inv_cancel_right]

end IU1077.Graded.Parameters
