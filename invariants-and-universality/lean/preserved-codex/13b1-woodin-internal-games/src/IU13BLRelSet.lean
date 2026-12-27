import IU13BLRelProject
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {n X Y U V F H J A B D E R S i j s t a u v : M.obj}

def Restricted (M : ZFCModel.{0}) (O n A B U V F H D E : M.obj) :=
  ∃ d e, M.atPair O d e ∧ Region M n A U F D d ∧ Region M n B V H E e

theorem rel_set (O n A B U V F H : M.obj) :
    ∃ L, ∀ D E, M.atPair L D E ↔ Restricted M O n A B U V F H D E := by
  let args := push O (push n (push A (push B (push U (push V (push F (M.env H)))))))
  obtain ⟨L,h⟩ := M.relate (M.power U) (M.power V) args
    (fun s => ∃ d e, M.atPair (s 2) d e ∧ Region M (s 3) (s 4) (s 6) (s 8) (s 0) d ∧
      Region M (s 3) (s 5) (s 7) (s 9) (s 1) e)
    (by apply ZFCModel.D.some; apply ZFCModel.D.some
        exact (ZFCModel.D.atPair M 7 1 0).both
          ((dRegion M 8 9 11 13 2 1).both (dRegion M 8 10 12 14 3 0)))
  change M.Rel (M.power U) (M.power V) L (Restricted M O n A B U V F H) at h
  refine ⟨L,fun D E => ?_⟩
  constructor
  · intro p
    obtain ⟨a,b,r,t,l⟩ := h.1 _ p
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) l
    exact (h.2 _ _ r t).mp p
  · rintro k
    obtain ⟨d,e,p,x,y⟩ := k
    exact (h.2 _ _ ((M.laws.power_spec _ _).mpr x.1)
        ((M.laws.power_spec _ _).mpr y.1)).mpr ⟨d,e,p,x,y⟩
end IU13B1.Large.Lift
