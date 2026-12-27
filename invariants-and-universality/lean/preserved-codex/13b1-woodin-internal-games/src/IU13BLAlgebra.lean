import IU13BLMakeAtom
import IU13BLTrAtom

/-! A set of paired interpretations. It is defined internally by
Separation in E on the old graph of the ground embedding. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {n W U R S A B D i j p s X N : M.obj}
open IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU13B1.SmallNames Emb.Eval
variable {E : ZFCModel.{0}} {e : Inclusion M E} {T Y Z L t y z : E.obj}
  {k r u x : M.obj}
variable {P : IU11121.Forcing.Order M.toSets} (C : Presentation P)
  {G : Set M.obj} (g : Generic P G) {F K H V : E.obj}
variable {J : M.obj} {F' K' : E.obj}

def Models (e : Inclusion M E) (G : Set M.obj) (T : E.obj) (X J n U : M.obj)
    (F F' K K' : E.obj) :=
  ∃ A, M.mem A X ∧ Interprets e G T n U F A K ∧
    Interprets e G T n (M.app J U) F' (M.app J A) K'

theorem algebra_set (tf : Trace e G T) (m : M.Map J X N)
    (tu : Tuples M n W U) (tu' : Tuples M n (M.app J W) (M.app J U))
    (v : codes E (e.j n) Y F) (v' : codes E (e.j n) Z F') :
    ∃ H, ∀ K K', E.atPair H K K' ↔ Models e G T X J n U F F' K K' := by
  let args := push (e.j X) (push (e.j J) (push T (push (e.j n) (push (e.j U)
    (push (e.j (M.app J U)) (push F (E.env F')))))))
  obtain ⟨H,h⟩ := E.relate (E.power F) (E.power F') args
    (fun s => ∃ a b, E.mem a (s 2) ∧ E.atPair (s 3) a b ∧
      Meaning E (s 4) (s 5) (s 6) (s 8) a (s 0) ∧
      Meaning E (s 4) (s 5) (s 7) (s 9) b (s 1))
    (by apply ZFCModel.D.some; apply ZFCModel.D.some
        exact (ZFCModel.D.atom E 1 7).both ((ZFCModel.D.atPair E 8 1 0).both
          ((dMeaning E 9 10 11 13 1 2).both (dMeaning E 9 10 12 14 0 3))))
  change E.Rel (E.power F) (E.power F') H
    (fun D D' => ∃ a b, E.mem a (e.j X) ∧ E.atPair (e.j J) a b ∧
      Meaning E T (e.j n) (e.j U) F a D ∧
      Meaning E T (e.j n) (e.j (M.app J U)) F' b D') at h
  refine ⟨H,fun D D' => ?_⟩
  constructor
  · intro p
    obtain ⟨a,b,r,t',l⟩ := h.1 _ p
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) l
    obtain ⟨k,k',u,edge,a1,a2⟩ := (h.2 _ _ r t').mp p
    obtain ⟨A,ma,rfl⟩ := (e.members _ _).mp u
    rw [← from_edge m ma edge] at a2
    exact ⟨A,ma,(meaning_iff tf tu v).mp a1,(meaning_iff tf tu' v').mp a2⟩
  · rintro ⟨A,ma,a1,a2⟩
    exact (h.2 _ _ ((E.laws.power_spec _ _).mpr a1.1) ((E.laws.power_spec _ _).mpr a2.1)).mpr
      ⟨_,_,(e.mem _ _).mpr ma,(e.graph _ _ _).mpr (m.2 _ ma).2,
        (meaning_iff tf tu v).mpr a1,(meaning_iff tf tu' v').mpr a2⟩

end IU13B1.Large.Lift
