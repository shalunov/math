import IU13BCertLabels

namespace IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


/-- Poset legality includes endpoint membership, hence a reported
order on the candidate's carrier remains a real order on those same
objects when decoded in the larger model. -/
def Ordered (M : ZFCModel.{0}) (C E : M.obj) :=
  (∀ p, M.mem p C → M.atPair E p p) ∧
  (∀ p q, M.atPair E p q → M.mem p C ∧ M.mem q C) ∧
  ∀ p q r, M.atPair E p q → M.atPair E q r → M.atPair E p r

theorem ordered : Ordered M L.carrier L.edges := by
  refine ⟨fun _ m => (diag L).mpr ((L.valid _).mp m),?_,?_⟩
  · intro p q e
    have v := (L.edge _ _).mp e
    exact ⟨(L.valid _).mpr v.1,(L.valid _).mpr v.2.1⟩
  exact fun _ _ _ a b => (L.edge _ _).mpr (((L.edge _ _).mp a).trans ((L.edge _ _).mp b))

def poset (o : Ordered M C E) : IU11121.Forcing.Order M.toSets where
  valid p := M.mem p C
  below := M.atPair E
  refl := o.1
  trans := fun {_ _ _} _ _ _ => o.2.2 _ _ _

def presentation (o : Ordered M C E) : Presentation (poset o) where
  carrier := C
  edges := E
  valid := fun _ => Iff.rfl
  edge := fun p q => ⟨fun h => ⟨(o.2.1 p q h).1,(o.2.1 p q h).2,h⟩,fun h => h.2.2⟩

theorem upOrder (M : ZFCModel.{0}) (C E : Nat) :
    Up M (fun s => Ordered M (s C) (s E)) := by
  unfold Ordered
  apply Up.both
  · apply Up.all (Up.guard (atom M 0 (C+1)) (edge M (E+1) 0 0).up)
    exact fun _ t _ m _ n => t _ (m C) _ (not_imp.mp n).1
  apply Up.both
  · apply Up.all₂ (Up.guard (edge M (E+2) 1 0)
      ((atom M 1 (C+2)).up.both (atom M 0 (C+2)).up))
    exact fun _ t _ m _ _ n => entry_inside t (m E) (not_imp.mp n).1
  apply Up.all₃ (Up.guard (edge M (E+3) 2 1)
    (Up.guard (edge M (E+3) 1 0) (edge M (E+3) 2 0).up))
  intro _ t _ m _ _ _ n
  obtain ⟨x,y⟩ := not_imp.mp n
  exact ⟨(entry_inside t (m E) x).1,entry_inside t (m E) (not_imp.mp y).1⟩

def Asserts (M : ZFCModel.{0}) (yes : Bool) (s : Env M) :=
  Ordered M (s 6) (s 5) ∧ ∃ t, Record M yes (s 6) (s 5) (s 4) (s 3) (s 2) (s 1)
    (s 0) (s 7) (s 8) t

theorem upAsserts (M : ZFCModel.{0}) (yes : Bool) : Up M (Asserts M yes) := by
  unfold Asserts
  apply Up.both (upOrder M 6 5)
  apply Up.some
  exact upRecord M yes 7 6 5 4 3 2 1 8 9 0

theorem asserts_iff [Countable M.obj] (yes : Bool) (r K f U b x y w : M.obj) :
    Asserts M yes (data M L.carrier L.edges r K f U b x y w) ↔
    Can M yes L.carrier L.edges r K f U b x y :=
  (and_iff_right (ordered L)).trans (record_iff L yes r K f U b x y)

end IU13B.ModelBT.Wadge.Projective.Short.Certificate
