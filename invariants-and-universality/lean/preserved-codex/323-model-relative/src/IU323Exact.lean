import IU323Ordinal
import IU323Fiber
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
variable {I : Type} [Finite I] {n : Nat}
variable {T : Type} {t : T} {G : CE.System T} {s r : Fin n → M.obj}

theorem noOmega (h : Alternatives M a) : ¬ Size M a M.omega := by
  rintro ⟨s,_,⟨u,v⟩,q⟩
  let F := fun z => pick M.empty (fun x => M.mem x a ∧ read M s x = z)
  have d : V (base M) F := by unfold F; apply V.pick (V.const _); fo
  have rev (x : M.obj) (hx : M.mem x a) : F (read M s x) = x :=
    pick_spec (p:=fun y => M.mem y a ∧ read M s y = read M s x) ⟨hx,rfl⟩
      (fun _ k => v _ _ k.1 hx k.2)
  have inv (i : N M) : M.mem (F i.v) a ∧ read M s (F i.v) = i.v := by
    obtain ⟨x,hx,k⟩ := q i.v i.ok
    rw [← k,rev x hx]; exact ⟨hx,rfl⟩
  exact h.2 ⟨counted d (fun x hx => ⟨⟨_,u x hx⟩,rev x hx⟩),infiniteOf d (fun i => (inv i).1)
    (fun i j e => N.ext ((inv i).2.symm.trans ((congrArg (read M s) e).trans (inv j).2)))⟩

def Printed (M : Model.{u}) (a : M.obj) :=
  ((∃ m : N M, Size M a m.v) ∨ Size M a (C M) ∨ Size M a (X M)) ∧ ¬ Size M a M.omega

theorem toPrinted (h : Alternatives M a) : Printed M a :=
  ⟨h.1.imp_left ordinalSize,noOmega h⟩

theorem dPrinted (v : V A f) : D A (fun x => Printed M (f x)) := by
  unfold Printed
  repeat' first | with_reducible apply vSize | fo1

/-- Actual membership syntax for the size alternatives, before any
canonization hypothesis. The same formula works at every set a in M. -/
theorem printedFormula (M : Model.{u}) :
    ∃ (φ : Formula) (s : Nat → M.obj), ∀ a,
      φ.holds M.mem (push a s) ↔ Printed M a := by
  obtain ⟨l,h,e⟩ := dPrinted (V.root M)
  obtain ⟨s,hs⟩ := extract l h
  obtain ⟨φ,k⟩ := e id (fun i x => push x s i) hs
  exact ⟨φ,s,k⟩

theorem vFiber (o : Bool) (n : Nat) (e map : M.obj) :
    V (base M) (fiber M o n e map) := by
  unfold fiber
  apply vcut (V.const _)
  apply D.ex
  have v (i : Fin n) := (V.last (base M).up).rd (V.const (tag M i))
  exact (dAllowed _ v).and (((vpack o v).eq (V.last _).up).and
    (((V.const map).rd (vpack o (fun i => (V.const e).rd (v i)))).eq (V.root M).up.up))

theorem vCopyFiber (o : Bool) (n : Nat) (e map : M.obj) :
    V (base M) (copyFiber M o n e map) := by
  unfold copyFiber
  apply vcut (V.const _)
  apply D.and (by fo); apply D.ex; apply D.and (by fo)
  exact (vlift _ _ _ (V.last _)).eq (V.last _).up

theorem fiber_sizes_3_2_3 {e Y : M.obj} {arity : T → Nat} {ordered : T → Bool} {maps : T → M.obj}
    (h : Canonized M G e arity ordered maps Y) (t : T) (y : M.obj) :
    Printed M (fiber M (ordered t) (arity t) e (maps t) y) ∧
    Printed M (copyFiber M (ordered t) (arity t) e (maps t) y) :=
  (fiberSizes h t y).imp toPrinted toPrinted

/-- One code per family member for the assignment from every answer to its fiber.
These are functions of the model even if its natural numbers are nonstandard. -/
theorem levelGraphs (Y e map : M.obj) (n : Nat) (o : Bool) :
    (∃ s, GraphOn M Y (fiber M o n e map) s) ∧
    (∃ s, GraphOn M Y (copyFiber M o n e map) s) :=
  ⟨graph Y (vFiber o n e map),graph Y (vCopyFiber o n e map)⟩

end IU323
