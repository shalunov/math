import IU13BTailOver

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


open IU13B2.Dyadic.Fragment
variable {O : IU11121.Forcing.Order V.toSets} (N : Presentation O)

def Slot (V : ZFCModel.{0}) (a F R p l : V.obj) :=
  V.mem p R ∧ ∃ v b d, V.atPair p a v ∧ interpret V F v = V.ordered b d ∧ V.mem l b

/-- The graph name is fixed over the intermediate model using the
actual prior generic F and the old, possibly nonzero, coordinate. -/
def GraphName (a F R f : V.obj) :=
  ∀ {G}, ∀ g : Generic O G, ∀ x y, real V x → real V y →
    ((extension N g).atPair (g.name f) (check N g x) (check N g y) ↔
      ∃ p ∈ G, Slot V a F R p (V.ordered x y))

theorem graph_name (a F R : V.obj) : ∃ f, GraphName N a F R f := by
  obtain ⟨H,t,m⟩ := ground_transitive_cover V R
  obtain ⟨_,w,u⟩ := Read.evaluate t F
  have value {r v} (l : V.mem r R) (e : V.atPair r a v) :
      V.atPair w v (interpret V F v) := by
    have h := (Fragment.components t (t _ (t _ m _ l) _ e)).2
    rw [interpret,←(interprets V F v).choose_spec _ _ _ u h]
    exact (u.map.2 _ h).2
  obtain ⟨A,i⟩ := V.cartesian (C V) (C V)
  obtain ⟨U,h⟩ := V.relate A N.carrier (push a (push w (V.env R)))
    (fun s => V.mem (s 1) (s 4) ∧ ∃ v b d, V.atPair (s 1) (s 2) v ∧
      (∃ y, V.atPair (s 3) v y ∧ y = V.ordered b d) ∧ V.mem (s 0) b) (by int16410)
  obtain ⟨f,k⟩ := marked N A U
  refine ⟨f,?_⟩
  intro G g x y hx hy
  let e := checkInclusion N g
  have z := (i _).mpr ⟨x,y,hx,hy,rfl⟩
  change g.mem ((extension N g).ordered (e.j x) (e.j y)) (g.name f) ↔ _
  rw [←e.ordered]
  apply (k g _).trans
  constructor
  · rintro ⟨l,_,j,r,r₀,b⟩
    have o : l = V.ordered x y := e.inj _ _ j
    subst l
    obtain ⟨w',v,b,d,j,⟨_,l,rfl⟩,n⟩ := (h.2 _ _ z ((N.valid _).mpr (g.valid _ r₀))).mp b
    exact ⟨r,r₀,w',v,b,d,j,(map_at u.map (value w' j)).symm.trans (map_at u.map l),n⟩
  rintro ⟨r,r₀,q,v,b,d,j,l,n⟩
  exact ⟨_,z,rfl,_,r₀,(h.2 _ _ z ((N.valid _).mpr (g.valid _ r₀))).mpr
    ⟨q,v,b,d,j,⟨_,value q j,l⟩,n⟩⟩

end IU13B1.Tail
