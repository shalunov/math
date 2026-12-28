import IU13BSparseAntichain

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
variable {M : ZFCModel.{0}} {w : Stock V} {w' : Stock M}


theorem slot_rows (F R J a : V.obj) (h : real V x) :
    ∃ U, V.Rel (C V) J U (fun y p => Tail.Slot V a F R p (V.ordered x y)) := by
  obtain ⟨W,m⟩ := V.cartesian (C V) (C V)
  obtain ⟨ρ,u⟩ := lookup V (V.power W) R a F
  obtain ⟨B,v⟩ := V.relate (C V) J (push ρ (V.env x))
    (fun s => ∃ t z, t = V.ordered (s 3) (s 0) ∧ z = V.pair t t ∧ V.atPair (s 2) z (s 1))
    (by int16410)
  refine ⟨B,v.1,?_⟩
  intro y p hy hp
  have b := (m _).mpr ⟨x,y,h,hy,rfl⟩
  have sub : V.mem (V.pair (V.ordered x y) (V.ordered x y)) (V.power W) := by
    apply (V.laws.power_spec _ _).mpr
    intro i e
    obtain rfl := or_self_iff.mp ((V.laws.pair_spec _ _ _).mp e)
    exact b
  rw [v.2 _ _ hy hp]
  change (∃ t z, t = V.ordered x y ∧ z = V.pair t t ∧ V.atPair ρ z p) ↔ _
  constructor
  · rintro ⟨_,_,rfl,rfl,l⟩
    obtain ⟨e,t,f,d,i,q,j⟩ := (u _ sub p).mp l
    exact ⟨e,t,f,d,i,q,j _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))⟩
  rintro ⟨e,t,f,d,i,q,j⟩
  refine ⟨_,_,rfl,rfl,(u _ sub p).mpr ⟨e,t,f,d,i,q,?_⟩⟩
  intro z w
  obtain rfl := or_self_iff.mp ((V.laws.pair_spec _ _ _).mp w)
  exact j

end IU13B1.Sparse
