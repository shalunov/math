import B2InternalTraces
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B.ModelBT IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals
open IU13B.ModelBT.Line.Dyad IU13B.ModelBT.Wadge.Rank

theorem fullCylinder (ct : ∀ U, V.mem U T ↔ CantorOpen V U)
    (m : V.mem x (C V)) (i : V.mem k V.omega) :
    ∃ U, V.mem U T ∧ V.mem x U ∧ ∀ y, V.mem y U → V.mem y (C V) ∧ MatchesWord V x y k := by
  obtain ⟨U,q⟩ := V.cut (C V) (push x (V.env k)) (fun s => MatchesWord V (s 1) (s 0) (s 2))
    (by unfold MatchesWord; int16410)
  refine ⟨U,(ct _).mpr ⟨fun _ e => ((q _).mp e).1,?_⟩,
    (q _).mpr ⟨m,bits_refl V x k⟩,fun _ e => (q _).mp e⟩
  intro y e
  exact ⟨k,i,fun z n w => (q _).mpr ⟨n,bits_trans ((q _).mp e).2 w⟩⟩

theorem rectangleAt (ct : ∀ U, V.mem U T ↔ CantorOpen V U)
    (p : V.Product (C V) (C V) X) (u : planeOpen V X U) : OpenSquare V X T U := by
  refine ⟨u.1,?_⟩
  intro x y e
  obtain ⟨a,b,m,n,z⟩ := (p _).mp (u.1 _ e)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) z
  obtain ⟨k,i,d⟩ := u.2 _ _ e
  obtain ⟨F,v,w,s⟩ := fullCylinder ct m i
  obtain ⟨G,h,l,t⟩ := fullCylinder ct n i
  exact ⟨F,G,v,h,w,l,fun a b r q => d a b (s a r).1 (t b q).1 (s a r).2 (t b q).2⟩

theorem internalSquare (ct : ∀ U, V.mem U T ↔ CantorOpen V U)
    (p : V.Product (C V) (C V) X) (h : planeBorel V A) : BorelSquare V X T A := by
  obtain ⟨Y,q,u⟩ := h
  have z : Y = X := V.laws.ext _ _ fun x => (q x).trans (p x).symm
  subst Y
  exact ⟨u.1,fun _ s n => u.2 _ (eventFamily s) (fun _ m => n _ (rectangleAt ct p m))⟩

end IU13B2.Dyadic.InternalTree.Loom
