import IU13BTailDense

namespace IU13B1.Tail
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (o : OrderOn V P L) (pr : Projections V P L)
    (i : V.mem a V.omegaTwo) (c : Cut V P a Q)
    (N : Presentation (internalOrder (cut_order o c)))
    (h : Generic (internalOrder (cut_order o c)) Z)
    (g : Generic (internalOrder o) G) (seg : Z = segment V G Q)
    {U₀ : (extension N h).obj} (w : Carrier (checkInclusion N h) P a Z U₀)

def projected {W : ZFCModel.{0}} (e : Inclusion V W) (G : Set V.obj) : Set W.obj :=
  {x | ∃ p ∈ G, e.j p = x}

include pr i seg g h w
theorem quotient_generic :
    Generic (internalOrder (tail_order (checkInclusion N h) o w))
      (projected (checkInclusion N h) G) := by
  let e := checkInclusion N h
  apply (meeting_iff _).mpr
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro _ ⟨x,m,rfl⟩
    exact (w _).mpr ⟨x,inside o pr i c g seg x m,rfl⟩
  · obtain ⟨x,m⟩ := g.nonempty
    exact ⟨_,x,m,rfl⟩
  · rintro _ y ⟨x,m,rfl⟩ t l
    obtain ⟨y,k,rfl⟩ := (w _).mp t
    exact ⟨y,g.weaker _ m _ ⟨g.valid _ m,k.1,(e.graph _ _ _).mp l⟩,rfl⟩
  · rintro _ _ ⟨x,m,rfl⟩ ⟨y,t,rfl⟩
    obtain ⟨r,j,l,k⟩ := g.directed x m y t
    exact ⟨_,⟨r,j,rfl⟩,(e.graph _ _ _).mpr l.2.2,(e.graph _ _ _).mpr k.2.2⟩
  intro B d
  obtain ⟨x,b,u⟩ := dense o pr i c N h g seg w d
  exact ⟨_,u,x,b,rfl⟩

end IU13B1.Tail
