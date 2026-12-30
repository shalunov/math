import B2MoveLift
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

def MarkAgreement (V : ZFCModel.{0}) (B : V.obj) (R : V.obj → V.obj → Prop) :=
  ∀ s t : Nat → V.obj, (∀ i, R (s i) (t i)) → sharpSame V B s t

def markedDefines (V : ZFCModel.{0}) (B : V.obj) (s : Nat → V.obj) (f : Formula) (x : V.obj) :=
  sharpLiteralConstructible V B x ∧ ∀ y, sharpLiteralConstructible V B y →
    (sharpSat V B (push y s) f ↔ y = x)

def definedPair (V : ZFCModel.{0}) (B : V.obj) (R : V.obj → V.obj → Prop) (x y : V.obj) :=
  ∃ (s t : Nat → V.obj) (f : Formula), (∀ i, R (s i) (t i)) ∧
    markedDefines V B s f x ∧ markedDefines V B t f y

variable {R : V.obj → V.obj → Prop}

theorem definedPair.self (h : R x y) (a : sharpLiteralConstructible V B x)
    (b : sharpLiteralConstructible V B y) : definedPair V B R x y :=
  ⟨V.env x,V.env y,.eq 0 1,fun _ => h,⟨a,fun _ _ => Iff.rfl⟩,b,fun _ _ => Iff.rfl⟩

theorem markedDefines.fixed {d : Formula} (h : markedDefines V B s d x)
    (k : ∀ i, R (s i) (s i)) : definedPair V B R x x := ⟨s,s,d,k,h,h⟩

def blockSlot (i : Nat) := push 0 (fun n => Nat.pair i n + 1)

def blockParams {A : Type} (s : Nat → Nat → A) (n : Nat) := s n.unpair.1 n.unpair.2

theorem markedDefines.block (i : Nat) {a : Nat → Nat → V.obj} {d : Formula}
    (h : markedDefines V B (a i) d x) :
    markedDefines V B (blockParams a) (sharpRename (blockSlot i) d) x := by
  refine ⟨h.1,?_⟩
  intro y c
  have e : push y (blockParams a) ∘ blockSlot i = push y (a i) := by
    funext n
    cases n with
    | zero => rfl
    | succ n => simp [blockParams,blockSlot,push,Function.comp_apply]
  exact (sharp_class_rename _ _ _ _ _).trans (by rw [e]; exact h.2 y c)

theorem sharpSame.definitions {φ : Nat → Formula}
    {a b : Nat → V.obj} (h : sharpSame V B s t)
    (x : ∀ i, markedDefines V B s (φ i) (a i))
    (y : ∀ i, markedDefines V B t (φ i) (b i)) :
    sharpSame V B a b := by
  intro f
  have step {s t a b : Nat → V.obj} (u : sharpSame V B s t)
      (r : ∀ i, markedDefines V B s (φ i) (a i)) (q : ∀ i, markedDefines V B t (φ i) (b i))
      (m : sharpSat V B a f) : sharpSat V B b f := by
    obtain ⟨v,w,j⟩ := u.transfer φ f a
      (fun i => ⟨(r i).1,((r i).2 _ (r i).1).mpr rfl⟩)
      (fun i => ⟨_,(q i).1,((q i).2 _ (q i).1).mpr rfl⟩) m
    have e : v = b := funext fun i => ((q i).2 _ (w i).1).mp (w i).2
    exact e ▸ j
  exact ⟨step h x y,step h.rev y x⟩

theorem MarkAgreement.definitions (h : MarkAgreement V B R) :
    MarkAgreement V B (definedPair V B R) := by
  intro s t p
  choose a b f e x y using p
  have q := h (blockParams a) (blockParams b) fun i => e _ _
  exact q.definitions (φ := fun i => sharpRename (blockSlot i) (f i))
    (fun i => (x i).block i) (fun i => (y i).block i)

end IU13B2.Dyadic.InternalTree.Loom
