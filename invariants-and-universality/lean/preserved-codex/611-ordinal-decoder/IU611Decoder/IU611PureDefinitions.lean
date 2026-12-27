import IU611GraphEnvelope

/-! The ordinal definition predicate itself in the pure language. This permits changing from two decoded parameters to a single ordinal tag. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} [z : ZF M]
variable {E : Frame M α}

theorem Pure.vLaw {i f t : α → M.obj} (hi : Var E i) (hf : Var E f) (ht : Var E t) :
    Pure E (fun x => VLaw M (i x) (f x) (t x)) := by
  unfold VLaw; repeat' pureStep

theorem Pure.vStage {i t : α → M.obj} (hi : Var E i) (ht : Var E t) :
    Pure E (fun x => VStage M (i x) (t x)) := by
  change Pure E (fun x => M.Ordinal (i x) ∧ ∃ f, (GraphOn M f (i x) ∧
    ∀ j, M.mem j (i x) → ∃ g v, GraphOn M g j ∧ M.sub g f ∧ M.atPair f j v ∧
      VLaw M j g v) ∧ VLaw M (i x) f (t x))
  repeat' first | apply Pure.vLaw | apply Pure.graph | pureStep

theorem Pure.stacks {u v : α → M.obj} (hu : Var E u) (hv : Var E v) :
    Pure E (fun x => Stacks M (u x) (v x)) := by unfold Stacks;repeat' first | apply Pure.graph | pureStep

theorem Pure.pushes {u v w : α → M.obj} (hu : Var E u) (hv : Var E v) (hw : Var E w) :
    Pure E (fun x => Pushes M (u x) (v x) (w x)) := by unfold Pushes;repeat' first | apply Pure.graph | pureStep

theorem Pure.node {p t i j : α → M.obj} (hp : Var E p) (ht : Var E t) (hi : Var E i) (hj : Var E j) :
    Pure E (fun x => Node M (p x) (t x) (i x) (j x)) := by unfold Node;repeat' first | apply Pure.graph | pureStep

theorem Pure.atom {b p v : α → M.obj} (hb : Var E b) (hp : Var E p) (hv : Var E v) :
    Pure E (fun x => Atom M (b x) (p x) (v x)) := by
  unfold Atom
  repeat' first | apply Pure.node | apply Pure.stacks | apply Pure.pushes | pureStep

theorem Pure.impl {b p v q w k h : α → M.obj} (hb : Var E b) (hp : Var E p) (hv : Var E v)
    (hq : Var E q) (hw : Var E w) (hk : Var E k) (hh : Var E h) :
    Pure E (fun x => Impl M (b x) (p x) (v x) (q x) (w x) (k x) (h x)) := by
  unfold Impl
  repeat' first | apply Pure.node | apply Pure.stacks | apply Pure.pushes | pureStep

theorem Pure.forallN {a b p v q w : α → M.obj} (ha : Var E a) (hb : Var E b) (hp : Var E p)
    (hv : Var E v) (hq : Var E q) (hw : Var E w) :
    Pure E (fun x => ForallN M (a x) (b x) (p x) (v x) (q x) (w x)) := by
  unfold ForallN
  apply Pure.and
  · refine Pure.congr (P:=fun x => ∃ i, i = M.succ M.two ∧ Node M (p x) i (q x) (q x)) ?_ ?_
    · repeat' first | apply Pure.node | pureStep
    intro x
    exact ⟨fun ⟨_,e,k⟩ => e ▸ k,fun k => ⟨_,rfl,k⟩⟩
  repeat' first | apply Pure.pushes | pureStep

theorem Pure.step {a b u p v : α → M.obj} (ha : Var E a) (hb : Var E b) (hu : Var E u)
    (hp : Var E p) (hv : Var E v) :
    Pure E (fun x => Step M (a x) (b x) (u x) (p x) (v x)) := by
  unfold Step
  repeat' first | apply Pure.atom | apply Pure.impl | apply Pure.forallN | apply Pure.stacks | apply Pure.pushes | pureStep

theorem Pure.derives {a b p v : α → M.obj} (ha : Var E a) (hb : Var E b)
    (hp : Var E p) (hv : Var E v) :
    Pure E (fun x => Derives M (a x) (b x) (p x) (v x)) := by
  unfold Derives ClosedIn
  repeat' first | apply Pure.step | apply Pure.stacks | apply Pure.pushes | pureStep

theorem Pure.ordList {n f : α → M.obj} (hn : Var E n) (hf : Var E f) :
    Pure E (fun u => OrdList M (n u) (f u)) := by unfold OrdList;repeat' first | apply Pure.graph | pureStep

theorem Pure.tail {u n f s : α → M.obj} (hu : Var E u) (hn : Var E n) (hf : Var E f) (hs : Var E s) :
    Pure E (fun z => Tail M (u z) (n z) (f z) (s z)) := by unfold Tail;repeat' first | apply Pure.graph | pureStep

theorem Pure.realizes {b v u a n f x : α → M.obj} (hb : Var E b) (hv : Var E v) (hu : Var E u)
    (ha : Var E a) (hn : Var E n) (hf : Var E f) (hx : Var E x) :
    Pure E (fun z => Realizes M (b z) (v z) (u z) (a z) (n z) (f z) (x z)) := by
  unfold Realizes
  repeat' first | apply Pure.tail | apply Pure.stacks | apply Pure.pushes | pureStep

theorem Pure.definesAt {u a i p n f x : α → M.obj} (hu : Var E u) (ha : Var E a)
    (hi : Var E i) (hp : Var E p) (hn : Var E n) (hf : Var E f) (hx : Var E x) :
    Pure E (fun z => DefinesAt M (u z) (a z) (i z) (p z) (n z) (f z) (x z)) := by
  unfold DefinesAt
  repeat' first | apply Pure.realizes | apply Pure.ordList | apply Pure.vStage | apply Pure.derives | apply Pure.stacks | apply Pure.pushes | pureStep

theorem Pure.evalOD {u a i x : α → M.obj} (hu : Var E u) (ha : Var E a) (hi : Var E i) (hx : Var E x) :
    Pure E (fun z => EvalOD M (u z) (a z) (i z) (x z)) := by
  unfold EvalOD Description
  repeat' first | apply Pure.definesAt | apply Pure.interpret | pureStep

end IU611.L
