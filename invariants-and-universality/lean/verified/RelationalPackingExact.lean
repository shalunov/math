module
public import RelationalShapeExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Packing
open IU.Root IU.Root.Ch17.JointGroups
noncomputable section

def clamp {n r : ℕ} (hn : 0 < n) (i : Fin r) : Fin n :=
  ⟨min i.val (n-1),by omega⟩

theorem clamp_castLE {n r : ℕ} (hn : 0 < n) (hle : n ≤ r) (i : Fin n) :
    clamp hn (Fin.castLE hle i) = i := by
  apply Fin.ext
  change min i.val (n-1) = i.val
  omega

theorem relationTag_card {I : Type u} (ar : I → ℕ) {r : ℕ} (har : ∀ i, ar i ≤ r)
    {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hI : Cardinal.mk I ≤ a) :
    Cardinal.mk (Σ i, Fin (ar i)) ≤ a := by
  let f (x : Σ i, Fin (ar i)) : I × ULift.{u} (Fin r) := (x.1,⟨Fin.castLE (har x.1) x.2⟩)
  have hf : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have hh : i = j := congrArg Prod.fst h
    subst j
    have hc := congrArg (fun z : I × ULift.{u} (Fin r) => z.2.down.val) h
    have hx : x = y := Fin.ext hc
    cases hx
    rfl
  have hc : Cardinal.mk (ULift.{u} (Fin r)) ≤ a := by
    rw [Cardinal.mk_uLift,Cardinal.mk_fin,Cardinal.lift_natCast]
    exact Cardinal.natCast_le_aleph0.trans ha
  exact (Cardinal.mk_le_of_injective hf).trans (slot_card_pair ha hI hc)

def relationTags {I : Type u} (ar : I → ℕ) {r : ℕ} (har : ∀ i, ar i ≤ r)
    {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hI : Cardinal.mk I ≤ a) :
    ((Σ i, Fin (ar i)) × Slot a) ↪ Slot a :=
  toOrdinalSlots (slot_card_pair ha (relationTag_card ar har ha hI) (Cardinal.mk_ord_toType a).le)

def packRelationTuple {I : Type u} {ar : I → ℕ} {a : Cardinal.{u}} {r : ℕ}
    (hp : ∀ i, 0 < ar i) (E : ((Σ i, Fin (ar i)) × Slot a) ↪ Slot a)
    (s : Σ i, (Fin (ar i) → Slot a)) (k : Fin r) : Slot a :=
  E (⟨s.1,clamp (hp s.1) k⟩,s.2 (clamp (hp s.1) k))

theorem packRelationTuple_injective {I : Type u} {ar : I → ℕ} {a : Cardinal.{u}} {r : ℕ}
    (k : Fin r) (hp : ∀ i, 0 < ar i) (hle : ∀ i, ar i ≤ r)
    (E : ((Σ i, Fin (ar i)) × Slot a) ↪ Slot a) :
    Function.Injective (packRelationTuple (r:=r) hp E) := by
  rintro ⟨j,x⟩ ⟨ℓ,y⟩ h
  have hj : j = ℓ := congrArg (fun v : (Σ i, Fin (ar i)) × Slot a => v.1.1)
    (E.injective (congrFun h k))
  subst ℓ
  have hx : x = y := by
    funext i
    have he := congrArg Prod.snd (E.injective (congrFun h (Fin.castLE (hle j) i)))
    change x (clamp (hp j) (Fin.castLE (hle j) i)) = y (clamp (hp j) (Fin.castLE (hle j) i)) at he
    simpa only [clamp_castLE] using he
  rw [hx]

section Packed
variable {I : Type u} {ar : I → ℕ} {r : ℕ} (k : Fin r)
variable (hp : ∀ i, 0 < ar i) (har : ∀ i, ar i ≤ r) {a b : Cardinal.{u}}
variable (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hI : Cardinal.mk I ≤ a)

abbrev relationBank := I → Fin r → Slot b

include k hp har ha hab hI in
theorem relational_full_upper [Nonempty I] (hbBank : Cardinal.mk (relationBank (I:=I) (r:=r) (b:=b)) ≤ b)
    (q : Cardinal.{u}) :
    ArrayCover r a b Bitslot.{u} q → FullRelCover ar a b q := by
  let E := relationTags ar har ha hI
  let : Nonempty (Σ j, (Fin (ar j) → Slot a)) := ⟨⟨Classical.choice inferInstance,fun _ => zeroSlot ha⟩⟩
  let enc := packRelationTuple (r:=r) hp E
  let dec := Function.invFun enc
  have hdec (t : Σ j, (Fin (ar j) → Slot a)) : dec (enc t) = t :=
    Function.leftInverse_invFun (packRelationTuple_injective k hp har E) t
  let ask (R : FullRel ar a) : Array r a Bitslot.{u} :=
    fun x => R (dec x).1 (dec x).2
  let B : Slot a × relationBank (I:=I) (r:=r) (b:=b) ↪ Slot b :=
    toOrdinalSlots (slot_card_pair (ha.trans hab) ((Cardinal.mk_ord_toType _).trans_le hab) hbBank)
  let : Nonempty (Slot a × relationBank (I:=I) (r:=r) (b:=b)) :=
    ⟨zeroSlot ha,fun _ _ => zeroSlot (ha.trans hab)⟩
  let de := Function.invFun B
  have hde (s : Slot a × relationBank (I:=I) (r:=r) (b:=b)) : de (B s) = s :=
    Function.leftInverse_invFun B.injective s
  let read (H : Array r b Bitslot.{u}) : FullRel ar b := fun j x =>
    H (fun k => (de (x (clamp (hp j) k))).2 j k)
  refine cofinalAt_of_coding ask read ?_ q
  rintro R H ⟨l,hl⟩
  let bLabel (x : Slot a) : relationBank (I:=I) (r:=r) (b:=b) :=
    fun j i => l i (E (⟨j,clamp (hp j) i⟩,x))
  let L : Slot a ↪ Slot b :=
    ⟨fun x => B (x,bLabel x),fun _ _ h => congrArg Prod.fst (B.injective h)⟩
  refine ⟨L,fun j x => ?_⟩
  change H (fun k => (de (B (x (clamp (hp j) k),bLabel (x (clamp (hp j) k))))).2 j k) = _
  simp only [hde]
  change H (fun i => l i (enc ⟨j,x⟩ i)) = _
  rw [hl]
  change R (dec (enc ⟨j,x⟩)).1 (dec (enc ⟨j,x⟩)).2 = _
  rw [hdec]

end Packed

#print axioms relational_full_upper
end
end IU.Root.Packing
