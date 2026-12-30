import B2MoveClosure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

def markedStep (V : ZFCModel.{0}) (B : V.obj) (R : V.obj → V.obj → Prop) :
    Nat → V.obj → V.obj → Prop
  | 0 => R
  | n+1 => definedPair V B (markedStep V B R n)

variable {R : V.obj → V.obj → Prop} {n m : Nat}

theorem MarkAgreement.step (h : MarkAgreement V B R) (n : Nat) :
    MarkAgreement V B (markedStep V B R n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.definitions

theorem markedStep.grow (h : markedStep V B R n x y) (a : sharpLiteralConstructible V B x)
    (b : sharpLiteralConstructible V B y) (p : n ≤ m) : markedStep V B R m x y := by
  induction p with
  | refl => exact h
  | step _ ih => exact definedPair.self ih a b

def fixedAt (V : ZFCModel.{0}) (B : V.obj) (R : V.obj → V.obj → Prop) (n : Nat) (x : V.obj) :=
  sharpLiteralConstructible V B x ∧ markedStep V B R n x x

theorem fixedAt.grow (h : fixedAt V B R n x) (p : n ≤ m) : fixedAt V B R m x :=
  ⟨h.1,h.2.grow h.1 h.1 p⟩

theorem fixedAt.input (a : sharpLiteralConstructible V B x) (p : R x x) : fixedAt V B R n x :=
  ⟨a,markedStep.grow (n := 0) p a a (Nat.zero_le _)⟩

theorem fixedAt.add {d : Formula} (h : markedDefines V B s d x)
    (l : ∀ i, fixedAt V B R n (s i)) : fixedAt V B R (n+1) x :=
  ⟨h.1,h.fixed (fun i => (l i).2)⟩

def collectSlot (d : Formula) :=
  Formula.all (sharpFIff (.mem 0 1) (sharpRename (push 0 (fun i => i+2)) d))

theorem fixedAt.collect {d : Formula} (xc : sharpLiteralConstructible V B x)
    (l : ∀ i, fixedAt V B R n (s i))
    (p : ∀ z, sharpLiteralConstructible V B z → (V.mem z x ↔ sharpSat V B (push z s) d)) :
    fixedAt V B R (n+1) x := by
  refine fixedAt.add (d := collectSlot d) ⟨xc,?_⟩ l
  intro y yc
  have tr := sharp_literal_constructible_transitive V B
  have e (z) (zc : sharpLiteralConstructible V B z) :
      sharpSat V B (push z (push y s)) (sharpFIff (.mem 0 1) (sharpRename (push 0 (fun i => i+2)) d)) ↔
        (V.mem z y ↔ V.mem z x) := by
    have q : push z (push y s) ∘ push 0 (fun i => i+2) = push z s := by
      funext i; cases i <;> rfl
    refine (sharp_sat_iff _ _ _).trans (iff_congr Iff.rfl ?_)
    exact (sharp_class_rename _ _ _ _ _).trans (by rw [q]; exact (p _ zc).symm)
  constructor
  · intro a
    apply V.laws.ext
    intro z
    exact ⟨fun b => ((e z (tr _ _ yc b)).mp (a z (tr _ _ yc b))).mp b,
      fun b => ((e z (tr _ _ xc b)).mp (a z (tr _ _ xc b))).mpr b⟩
  intro a z zc
  exact (e _ zc).mpr (by rw [a])

end IU13B2.Dyadic.InternalTree.Loom
