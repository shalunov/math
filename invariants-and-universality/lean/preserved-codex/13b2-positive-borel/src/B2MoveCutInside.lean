import B2MoveSetCut
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I J : V.obj → Prop}

theorem classElementary.within (e : classElementary V.mem I J) (c : I a) (d : Formula) :
    classElementary V.mem (insidePredicate V.mem I a d) (insidePredicate V.mem J a d) := by
  constructor
  · intro x u
    exact ⟨e.1 _ u.1,(e.2 (push x (fun _ => a))
      (by intro i; cases i with | zero => exact u.1 | succ => exact c) d).mp u.2⟩
  intro s m φ
  have w := e.2 (push a s) (by intro n; cases n with | zero => exact c | succ j => exact (m j).1)
    (sharpRelativize d 0 (sharpRename Nat.succ φ))
  rw [restrictInside,restrictInside] at w
  exact (sharp_class_rename V.mem (insidePredicate V.mem I a d) φ Nat.succ (push a s)).symm.trans
    (w.trans (sharp_class_rename V.mem (insidePredicate V.mem J a d) φ Nat.succ (push a s)))

theorem cut_inside (V : ZFCModel.{0}) (Z a : V.obj) (d : Formula) :
    ∃ U, ∀ z, V.mem z U ↔ insidePredicate V.mem (fun i => V.mem i Z) a d z := by
  let ρ : Nat → Nat := push 0 (fun _ => 2)
  let body := sharpRename ρ d
  obtain ⟨U,u⟩ := V.laws.separation (sharpRelativize (.mem 0 1) 1 body) (push Z (V.env a)) Z
  refine ⟨U,fun z => (u z).trans (and_congr_right fun _ => ?_)⟩
  rw [sharp_relativize]
  have r := sharp_class_rename V.mem (fun i => V.mem i Z) d ρ (push z (push Z (V.env a)))
  have eq : push z (push Z (V.env a)) ∘ ρ = push z (fun _ => a) := by
    funext i; cases i <;> rfl
  rw [eq] at r
  exact r

theorem classElementary.cut_within {Z : V.obj}
    (h : classElementary V.mem (fun i => V.mem i Z) J) (c : V.mem a Z) (d : Formula) :
    ∃ U, (∀ x, V.mem x U ↔ V.mem x Z ∧ insidePredicate V.mem J a d x) ∧
      classElementary V.mem (fun i => V.mem i U) (insidePredicate V.mem J a d) := by
  obtain ⟨U,m⟩ := cut_inside V Z a d
  have w := h.within c d
  refine ⟨U,fun x => (m x).trans ⟨fun p => ⟨p.1,w.1 x p⟩,?_⟩,?_⟩
  · rintro ⟨xZ,_,u⟩
    exact ⟨xZ,(h.2 (push x (fun _ => a))
      (by intro i; cases i with | zero => exact xZ | succ => exact c) d).mpr u⟩
  have eq : (fun i => V.mem i U) = insidePredicate V.mem (fun i => V.mem i Z) a d :=
    funext fun i => propext (m i)
  rw [eq]
  exact w

end IU13B2.Dyadic.InternalTree.Loom
