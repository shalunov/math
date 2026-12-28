import LoomDictionary
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax

theorem grid_up (d : Grid V π) (e : Inclusion V E) : Grid E (e.j π) := by
  obtain ⟨T,n,m,b⟩ := d
  have h := lift_map e m
  rw [e.natural] at h
  refine ⟨_,?_,h,lift_inj e m b⟩
  intro z
  rw [e.members]
  constructor
  · rintro ⟨x,y,rfl⟩
    obtain ⟨u,v,k,l,rfl⟩ := (n _).mp y
    exact ⟨_,_,(digit e _).mpr ⟨_,k,rfl⟩,(digit e _).mpr ⟨_,l,rfl⟩,e.ordered _ _⟩
  rintro ⟨u,v,k,l,rfl⟩
  obtain ⟨a,i,rfl⟩ := (digit e _).mp k
  obtain ⟨b,j,rfl⟩ := (digit e _).mp l
  exact ⟨_,(n _).mpr ⟨a,b,i,j,rfl⟩,e.ordered _ _⟩

def key (V : ZFCModel.{0}) (π k : V.obj) :=
  V.ordered V.omega (V.ordered V.empty (V.ordered V.one (V.ordered π k)))

theorem printed_iff : Printed V F Q (key V π k) ↔ LibraryOf V V.omega (C V) V.empty V.one π k Q F := by
  constructor
  · rintro ⟨o,c,z,u,i,j,a,b,d,p,q,r,t,w,l⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) p
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) q
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) r
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t
    have e : c = C V := V.laws.ext _ _ fun _ => (w _).trans (V.laws.power_spec _ _).symm
    exact e ▸ l
  exact fun l => ⟨_,C V,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,fun _ => V.laws.power_spec _ _,l⟩

theorem key_up (e : Inclusion V E) (π k : V.obj) : e.j (key V π k) = key E (e.j π) (e.j k) := by
  have v : e.j V.one = E.one := (e.succ _).trans (congrArg E.succ e.zero)
  unfold key
  simp only [e.ordered,e.natural,v,e.zero]

end IU13B2.Dyadic.InternalTree.Loom
