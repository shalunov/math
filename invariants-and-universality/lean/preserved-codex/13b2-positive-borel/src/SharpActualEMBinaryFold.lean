import SharpRelativization
import Separation16410

set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Free slots are the two external arguments. Bound slots count from
the oldest binder, so a fresh binder is placed at the last position. -/
abbrev SharpEMBinarySlot (k : Nat) := Fin 2 ⊕ Fin k

def sharpEMBinaryLift {k : Nat} (r : Nat → SharpEMBinarySlot k) :
    Nat → SharpEMBinarySlot (k+1) :=
  push (.inr (Fin.last k)) (fun i => Sum.map id Fin.castSucc (r i))

/-- Constructor and readback equations for a target of the fold.
The recursive translation does not require any semantic oracle. -/
structure SharpEMBinaryTarget (T : Nat → Type) where
  equal : ∀ {k}, SharpEMBinarySlot k → SharpEMBinarySlot k → T k
  member : ∀ {k}, SharpEMBinarySlot k → SharpEMBinarySlot k → T k
  falsum : ∀ {k}, T k
  implies : ∀ {k}, T k → T k → T k
  bind : ∀ {k}, T (k+1) → T k
  code : ∀ {k}, T k → (Fin 2 → Nat) → (Fin k → Nat) → Formula
  grow : ∀ {k}, (Fin k → Nat) → Fin (k+1) → Nat
  fresh : ∀ {k} (b : Fin k → Nat), grow b (Fin.last k) = 0
  old : ∀ {k} (b : Fin k → Nat) i, grow b i.castSucc = b i + 1
  code_equal : ∀ {k} (i j : SharpEMBinarySlot k) a b,
    code (equal i j) a b = .eq (Sum.elim a b i) (Sum.elim a b j)
  code_member : ∀ {k} (i j : SharpEMBinarySlot k) a b,
    code (member i j) a b = .mem (Sum.elim a b i) (Sum.elim a b j)
  code_falsum : ∀ {k} a (b : Fin k → Nat), code falsum a b = .bot
  code_implies : ∀ {k} (p q : T k) a b,
    code (implies p q) a b = .imp (code p a b) (code q a b)
  code_bind : ∀ {k} (p : T (k+1)) a b,
    code (bind p) a b = .all (code p (Nat.succ ∘ a) (grow b))

namespace SharpEMBinaryTarget
variable {T : Nat → Type} (L : SharpEMBinaryTarget T)

theorem lift_read {k : Nat} (r : Nat → SharpEMBinarySlot k) (a : Fin 2 → Nat)
    (b : Fin k → Nat) :
    Sum.elim (Nat.succ ∘ a) (L.grow b) ∘ sharpEMBinaryLift r =
      push 0 (fun i => Sum.elim a b (r i) + 1) := by
  funext i
  cases i with
  | zero => exact L.fresh b
  | succ i =>
    change Sum.elim (Nat.succ ∘ a) (L.grow b) (Sum.map id Fin.castSucc (r i)) =
      Sum.elim a b (r i) + 1
    cases r i with
    | inl j => rfl
    | inr j => exact L.old b j

/-- Literal compilation with a structural readback certificate. In
particular, an outer slot is never captured by a new quantifier. -/
def fold : ∀ (f : Formula) {k : Nat} (r : Nat → SharpEMBinarySlot k),
    {t : T k // ∀ a b, L.code t a b = sharpRename (Sum.elim a b ∘ r) f}
  | .eq i j, _, r => ⟨L.equal (r i) (r j), fun a b => L.code_equal _ _ a b⟩
  | .mem i j, _, r => ⟨L.member (r i) (r j), fun a b => L.code_member _ _ a b⟩
  | .bot, _, _ => ⟨L.falsum, fun a b => L.code_falsum a b⟩
  | .imp p q, _, r =>
    let u := fold p r
    let v := fold q r
    ⟨L.implies u.val v.val, fun a b =>
      (L.code_implies _ _ a b).trans
        ((congrArg (fun w => Formula.imp w _) (u.property a b)).trans
          (congrArg (Formula.imp _) (v.property a b)))⟩
  | .all p, _, r =>
    let u := fold p (sharpEMBinaryLift r)
    ⟨L.bind u.val, fun a b =>
      (L.code_bind _ a b).trans (congrArg Formula.all
        ((u.property _ _).trans (congrArg (fun σ => sharpRename σ p) (L.lift_read r a b))))⟩

def compile (r : Nat → Fin 2) (f : Formula) : T 0 :=
  (L.fold f (k := 0) (fun i => .inl (r i))).val

theorem read_compile (r : Nat → Fin 2) (f : Formula) (a : Fin 2 → Nat) (b : Fin 0 → Nat) :
    L.code (L.compile r f) a b = sharpRename (a ∘ r) f :=
  (L.fold f (k := 0) (fun i => .inl (r i))).property a b

theorem holds_compile (r : Nat → Fin 2) (f : Formula) (a : Fin 2 → Nat) (b : Fin 0 → Nat)
    {X : Type} (e : X → X → Prop) (s : Nat → X) :
    (L.code (L.compile r f) a b).holds e s ↔ f.holds e (fun i => s (a (r i))) := by
  rw [L.read_compile]
  exact sharp_rename e f _ s

end SharpEMBinaryTarget

/-- The validator passes the set to slot zero and the witness to slot
one. Every additional free variable repeats the chosen argument. -/
def sharpEMBinaryPad (tail : Fin 2) : Nat → Fin 2 :=
  push 0 (push 1 (fun _ => tail))

theorem sharp_actual_em_binary_pad (V : ZFCModel.{0}) (tail : Fin 2) (x y : V.obj) :
    (fun i => push x (V.env y) (sharpEMBinaryPad tail i).val) =
      push x (push y (V.env (push x (V.env y) tail.val))) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

theorem sharp_actual_em_binary_slots (V : ZFCModel.{0}) (x y : V.obj) :
    (fun i => push x (V.env y) (sharpEMBinaryPad 1 i).val) = push x (V.env y) := by
  rw [sharp_actual_em_binary_pad]
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

namespace SharpEMBinaryTarget
variable {T : Nat → Type} (L : SharpEMBinaryTarget T)

/-- Slot zero holds the set, and the witness fills each later slot. -/
theorem holds_binary (V : ZFCModel.{0}) (f : Formula) (x y : V.obj) (b : Fin 0 → Nat) :
    (L.code (L.compile (sharpEMBinaryPad 1) f) Fin.val b).holds V.mem (push x (V.env y)) ↔
      f.holds V.mem (push x (V.env y)) := by
  rw [L.holds_compile, sharp_actual_em_binary_slots]

/-- Slot zero holds the set, slot one the witness, and the set fills
each remaining slot. This is also valid under any number of binders. -/
theorem holds_binary_pad_x (V : ZFCModel.{0}) (f : Formula) (x y : V.obj) (b : Fin 0 → Nat) :
    (L.code (L.compile (sharpEMBinaryPad 0) f) Fin.val b).holds V.mem (push x (V.env y)) ↔
      f.holds V.mem (push x (push y (V.env x))) := by
  rw [L.holds_compile, sharp_actual_em_binary_pad]
  rfl

end SharpEMBinaryTarget
end IU13B2.Dyadic.InternalTree.Loom
