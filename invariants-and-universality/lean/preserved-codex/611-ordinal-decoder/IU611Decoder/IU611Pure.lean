import IU611ReflectOD

/-! A formula compiler with a strict parameter budget. Only variables, 0, 1, 2 and ω may be read. No unrestricted constant rule. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}

structure Frame (M : Sets.{u}) (α : Type u) where
  raw : IU622.Env M α
  zero : IU622.V raw (fun _ => M.empty)
  one : IU622.V raw (fun _ => M.one)
  two : IU622.V raw (fun _ => M.two)
  omega : IU622.V raw (fun _ => M.omega)

def Frame.next (E : Frame M α) : Frame M (α × M.obj) :=
  ⟨E.raw.up,E.zero.up,E.one.up,E.two.up,E.omega.up⟩

def Frame.fixed (M : Sets.{u}) (u : M.obj) : Frame M M.obj :=
  ⟨exactEnv M u,⟨4,fun _ => rfl⟩,⟨5,fun _ => rfl⟩,⟨6,fun _ => rfl⟩,⟨3,fun _ => rfl⟩⟩

def Var (E : Frame M α) (x : α → M.obj) := IU622.V E.raw x
def Pure (E : Frame M α) (P : α → Prop) := IU622.D E.raw P

variable {E : Frame M α} {P Q : α → Prop} {x y t : α → M.obj}

theorem Var.zero : Var E (fun _ => M.empty) := E.zero
theorem Var.one : Var E (fun _ => M.one) := E.one
theorem Var.two : Var E (fun _ => M.two) := E.two
theorem Var.omega : Var E (fun _ => M.omega) := E.omega
theorem Var.here : Var E.next Prod.snd := IU622.last E.raw
theorem Var.prev {x : α × M.obj → M.obj} (h : ∀ a b, x (a,b) = x (a,M.empty))
    (k : Var E (fun a => x (a,M.empty))) : Var E.next x := by
  obtain ⟨i,e⟩ := k
  exact ⟨i+1,fun a => (e a.1).trans (h a.1 a.2).symm⟩

theorem Pure.iff (h : Pure E P) (k : Pure E Q) : Pure E (fun x => P x ↔ Q x) := IU622.D.iff h k
theorem Pure.imp (h : Pure E P) (k : Pure E Q) : Pure E (fun x => P x → Q x) := IU622.D.imp h k
theorem Pure.or (h : Pure E P) (k : Pure E Q) : Pure E (fun x => P x ∨ Q x) := IU622.D.or h k
theorem Pure.and (h : Pure E P) (k : Pure E Q) : Pure E (fun x => P x ∧ Q x) := IU622.D.and h k
theorem Pure.neg (h : Pure E P) : Pure E (fun x => ¬ P x) := IU622.D.neg h
theorem Pure.congr (h : Pure E P) (k : ∀ x, P x ↔ Q x) : Pure E Q := IU622.D.congr h k
theorem Pure.ex {R : α → M.obj → Prop} (h : Pure E.next (fun x => R x.1 x.2)) :
    Pure E (fun x => ∃ y, R x y) := IU622.D.ex h
theorem Pure.all {R : α → M.obj → Prop} (h : Pure E.next (fun x => R x.1 x.2)) :
    Pure E (fun x => ∀ y, R x y) := IU622.D.all h

theorem Pure.eq (h : Var E x) (k : Var E y) : Pure E (fun z => x z = y z) := IU622.V.eq h k
theorem Pure.mem (h : Var E x) (k : Var E y) : Pure E (fun z => M.mem (x z) (y z)) :=
  IU622.V.mem h k
theorem Pure.sub (h : Var E x) (k : Var E y) : Pure E (fun z => M.sub (x z) (y z)) :=
  IU622.V.sub h k
theorem Pure.ord (h : Var E x) : Pure E (fun z => M.Ordinal (x z)) := IU622.V.ordinal h

variable [z : ZF M]

theorem Pure.succ (h : Var E x) (k : Var E y) : Pure E (fun z => x z = M.succ (y z)) :=
  IU622.V.successor (Native.pureZF z) k h
theorem Pure.op (g : Var E t) (h : Var E x) (k : Var E y) :
    Pure E (fun z => t z = M.ordered (x z) (y z)) :=
  IU622.V.ordered (Native.pureZF z) h k g
theorem Pure.edge (g : Var E t) (h : Var E x) (k : Var E y) :
    Pure E (fun z => M.atPair (t z) (x z) (y z)) :=
  IU622.V.atPair (Native.pureZF z) g h k
theorem Pure.map (g : Var E t) (h : Var E x) (k : Var E y) :
    Pure E (fun z => M.Map (t z) (x z) (y z)) :=
  IU622.V.map (Native.pureZF z) g h k

macro "pureStep" : tactic => `(tactic|
  first
    | apply Pure.ord | apply Pure.sub | apply Pure.map | apply Pure.edge | apply Pure.mem
    | apply Pure.op | apply Pure.succ | apply Pure.eq | apply Pure.and | apply Pure.or
    | apply Pure.iff | apply Pure.ex | apply Pure.all | apply Pure.neg | apply Pure.imp
    | assumption | exact Var.here | exact Var.zero | exact Var.one | exact Var.two
    | exact Var.omega | apply Var.prev (fun _ _ => rfl))

theorem Pure.graph (h : Var E x) (k : Var E y) :
    Pure E (fun z => GraphOn M (x z) (y z)) := by
  refine Pure.congr (P:=fun z => ∃ a, M.Map (x z) (y z) a) ?_ (fun _ => F.hasRange)
  repeat' pureStep

omit z in
theorem Pure.applied {ρ : α → Nat → M.obj} (φ : Formula)
    (h : ∀ i, Var E (fun x => ρ x i)) :
    Pure E (fun x => φ.holds M.mem (ρ x)) := by
  have k (i) : ∃ n, ∀ x, E.raw.get x n = ρ x i := h i
  obtain ⟨r,e⟩ := Classical.axiomOfChoice k
  exact ⟨F.ren r φ,fun x => F.renH φ (fun i => e i x)⟩

end IU611.L
