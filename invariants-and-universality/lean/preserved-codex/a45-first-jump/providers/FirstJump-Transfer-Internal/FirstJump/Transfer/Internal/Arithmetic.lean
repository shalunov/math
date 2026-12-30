import J821Budget

/-! Additive calculations in the actual model naturals. The scoped instances
let the additive decision procedure use the model's addition and order.
Only repeated addition by an external numeral uses Lean's natural numbers. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical

scoped instance : Add (N M) := ⟨plus⟩
scoped instance : SMul Nat (N M) := ⟨fun n a => Nat.rec 0 (fun _ s => plus s a) n⟩
scoped instance : Lean.Grind.NatModule (N M) where
  add_zero := p0
  add_comm := comm
  add_assoc := IU821FO.add_assoc
  zero_nsmul _ := rfl
  add_one_nsmul _ _ := rfl
scoped instance : Std.IsLinearOrder (N M) where
  le_refl := refl
  le_trans _ _ _ := ll
  le_antisymm _ _ := anti
  le_total a b := (total a b).imp_right le_of_lt
scoped instance : Std.LawfulOrderLT (N M) where
  lt_iff a b := ⟨fun h => ⟨le_of_lt h,fun v => nlt v h⟩,fun h =>
    (total b a).resolve_left h.2⟩
scoped instance : Lean.Grind.AddRightCancel (N M) where
  add_right_cancel a b c h := by
    change plus a c = plus b c at h
    rw [comm a c,comm b c] at h
    exact cancel h
scoped instance : Lean.Grind.OrderedAdd (N M) where
  add_le_left_iff {a b} c := by
    refine ⟨monoL c, fun h => (total a b).resolve_right fun g => nlt h ?_⟩
    change plus b c < plus a c
    rw [comm b c,comm a c]
    exact strictR c g

theorem plus_eq (a b : N M) : plus a b = a + b := rfl
theorem succ_add (a : N M) : S a = a + 1 := by
  change S a = plus a (S 0)
  rw [ps,p0]

end FirstJump.Transfer.Internal
