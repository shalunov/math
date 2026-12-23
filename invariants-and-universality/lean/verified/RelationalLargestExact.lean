module
public import RelationalShapeExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Packing
open IU.Root IU.Root.Ch17.JointGroups
noncomputable section

theorem relational_full_lower {I : Type u} {ar : I → ℕ} {r : ℕ} (j : I) (hj : ar j = r)
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (q : Cardinal.{u}) :
    FullRelCover ar a b q → ArrayCover r a b Bitslot.{u} q := by
  have hc : Cardinal.mk (ULift.{u} (Fin r)) ≤ a := by
    rw [Cardinal.mk_uLift,Cardinal.mk_fin,Cardinal.lift_natCast]
    exact Cardinal.natCast_le_aleph0.trans ha
  let E : (ULift.{u} (Fin r) × Slot a) ↪ Slot a :=
    toOrdinalSlots (slot_card_pair ha hc (Cardinal.mk_ord_toType a).le)
  let pack : (Fin r → Slot a) ↪ (Fin (ar j) → Slot a) :=
    ⟨fun x i => E (⟨Fin.cast hj i⟩,x (Fin.cast hj i)),by
      intro x y h
      funext i
      have hh := congrArg Prod.snd (E.injective (congrFun h (Fin.cast hj.symm i)))
      simpa only [Fin.cast_cast,Fin.cast_eq_self] using hh⟩
  let : Nonempty (Fin r → Slot a) := ⟨fun _ => zeroSlot ha⟩
  let de := Function.invFun pack
  have hp (x : Fin r → Slot a) : de (pack x) = x := Function.leftInverse_invFun pack.injective x
  let ask (A : Array r a Bitslot.{u}) : FullRel ar a :=
    Function.update (fun _ _ => ⟨false⟩) j (fun x => A (de x))
  let read (H : FullRel ar b) : Array r b Bitslot.{u} := fun x => H j (fun i => x (Fin.cast hj i))
  refine cofinalAt_of_coding ask read ?_ q
  rintro A H ⟨e,he⟩
  refine ⟨fun i x => e (E (⟨i⟩,x)),fun x => ?_⟩
  change H j (fun i => e (E (⟨Fin.cast hj i⟩,x (Fin.cast hj i)))) = A x
  change H j (fun i => e (pack x i)) = A x
  rw [he]
  unfold ask
  rw [Function.update_self,hp]

#print axioms relational_full_lower
end
end IU.Root.Packing
