import IU13BLTables

/-! Pointwise evaluation on internal finite tuples. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {n W U R S A B D i j p s X N : M.obj}
open IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU13B1.SmallNames Emb.Eval
variable {E : ZFCModel.{0}} {e : Inclusion M E} {T Y Z L t y z : E.obj}
  {k r u x : M.obj}

def Realizes (E : ZFCModel.{0}) (T n s t : E.obj) :=
  ∀ i, E.mem i n → ∃ a b, E.atPair s i a ∧ E.atPair t i b ∧ Value E T a b

theorem dRealizes (E : ZFCModel.{0}) (T n s t : Nat) :
    E.D (fun a => Realizes E (a T) (a n) (a s) (a t)) := by
  unfold Realizes
  apply ZFCModel.D.every
  apply ZFCModel.D.imp (ZFCModel.D.atom E 0 (n+1))
  apply ZFCModel.D.some
  apply ZFCModel.D.some
  exact (ZFCModel.D.atPair E (s+3) 2 1).both
    ((ZFCModel.D.atPair E (t+3) 2 0).both (dValue E (T+3) 1 0))

def ReadsAs (e : Inclusion M E) (T : E.obj) (n s : M.obj) (t : E.obj) :=
  ∀ i, M.mem i n → Value E T (e.j (M.app s i)) (E.app t (e.j i))

theorem from_edge (m : M.Map s n W) (hi : M.mem i n)
    (a : E.atPair (e.j s) (e.j i) y) : e.j (M.app s i) = y := by
  obtain ⟨u,x,p,g,rfl⟩ := Emb.Eval.old_edge e a
  obtain rfl := e.inj _ _ g
  exact congrArg e.j (map_at m p)

theorem real_iff (m : M.Map s n W) (l : E.Map t (e.j n) Y)
    (sub : M.sub k n) :
    Realizes E T (e.j k) (e.j s) t ↔ ReadsAs e T k s t := by
  constructor
  · intro u i hi
    obtain ⟨_,_,a,b,v⟩ := u _ ((e.mem _ _).mpr hi)
    rwa [from_edge m (sub _ hi) a,map_at l b]
  · intro u i hi
    obtain ⟨r,h,rfl⟩ := (e.members _ _).mp hi
    exact ⟨_,_,(e.graph _ _ _).mpr (m.2 _ (sub _ h)).2,(l.2 _ ((e.mem _ _).mpr (sub _ h))).2,u _ h⟩

theorem as_tuple (m : M.Map s n W) (tx : M.isTrans W) (w : World E T (e.j W) Y) :
    ∃ t, E.Map t (e.j n) Y ∧ ReadsAs e T n s t := by
  obtain ⟨a,h⟩ := E.relate (e.j n) Y (push (e.j s) (E.env T))
    (fun v => ∃ x, E.atPair (v 2) (v 0) x ∧ Value E (v 3) x (v 1))
    (by apply ZFCModel.D.some; exact (ZFCModel.D.atPair E 6 1 0).both (dValue E 7 0 2))
  change E.Rel (e.j n) Y a (fun i y => ∃ x, E.atPair (e.j s) i x ∧ Value E T x y) at h
  have ok (i) (hi : E.mem i (e.j n)) :
      ∃ y, E.mem y Y ∧ ∃ x, E.atPair (e.j s) i x ∧ Value E T x y := by
    obtain ⟨k,hk,rfl⟩ := (e.members _ _).mp hi
    obtain ⟨u,v⟩ := m.2 _ hk
    have x := (e.mem _ _).mpr u
    obtain ⟨y,k'⟩ := total (trans_image e tx) T x
    exact ⟨_,(w _).mpr ⟨_,x,k'⟩,_,(e.graph _ _ _).mpr v,k'⟩
  obtain ⟨t,l,r⟩ := select h ok
  refine ⟨_,l,fun i hi => ?_⟩
  obtain ⟨_,a',v⟩ := r _ ((e.mem _ _).mpr hi)
  rwa [from_edge m hi a']

end IU13B1.Large.Lift
