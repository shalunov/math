import IU13BWLift
import IU13BEmbSat

/-! A name closed under all valid equality rows recognizes the value
of each active entry, independently of the representing name. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}

open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

variable {Q : IU11121.Forcing.Order M.toSets} (C : Presentation Q) {W : Set M.obj} (w : Generic Q W)
variable {X x y p : M.obj}

variable {S : M.obj}

include w in
theorem sat_read (tf : Same A g W T) (tx : M.isTrans X)
    (cr : CompleteRows C X S) (sat : Saturated M C.edges S B) (key : Keys M B X)
    (mx : M.mem x X) (u : Value (extension A g) T (check A g x) U)
    (z : Value (extension A g) T (check A g B) Z) :
    (extension A g).mem U Z ↔ Read A g T B x := by
  constructor
  · intro m
    obtain ⟨v,⟨i,hi,a⟩,r⟩ := z.children.2 _ m
    obtain ⟨k,_,_,rfl,_⟩ := Emb.Eval.old_edge (base A g) a
    obtain ⟨p,hp,l⟩ := (visible A g tf _ _).mp ⟨i,hi,a⟩
    have mk := key _ _ l
    have eq := (quotient_value A g C w tf tx mk mx r u).mpr rfl
    obtain ⟨q,hq,s⟩ := w.name_eq.mp eq
    obtain ⟨t',ht,c,d⟩ := w.directed _ hp _ hq
    have row := (cr.bisim tx c.1 mk mx).mpr ((match_iff C c.1).mpr (s.mono d))
    exact (visible A g tf _ _).mpr ⟨t',ht,sat _ _ _ _ ((C.edge _ _).mpr c) l row⟩
  · intro k
    obtain ⟨y,e,h⟩ := z.children.1 _ k
    exact e.unique u ▸ h

end IU13B1.SmallNames
