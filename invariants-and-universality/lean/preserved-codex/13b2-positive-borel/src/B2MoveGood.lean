import B2MoveBlocks
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

open IU16410.ZFCModel.Bank13B2
variable {J : V.obj → Prop} {i l r U L H F D : V.obj}

def later {n : Nat} (V : ZFCModel.{0}) (J : V.obj → Prop) (i : V.obj) (s : Fin n → V.obj) :=
  (∀ a, J (s a) ∧ ¬V.mem (s a) i) ∧ ∀ a b, a < b → V.mem (s a) (s b)

def varies {n : Nat} (V : ZFCModel.{0}) (i : V.obj) (P : V.obj → Prop)
    (s t : Fin n → V.obj) (x y : V.obj) :=
  (x = y ∧ (P x ∨ V.mem x i)) ∨ ∃ a, s a = x ∧ t a = y

def goodAt (V : ZFCModel.{0}) (I J P : V.obj → Prop) :=
  ∀ i, J i → ∀ n, ∀ s t : Fin n → V.obj, later V J i s → later V J i t →
    ∀ u v : Nat → V.obj, (∀ a, varies V i P s t (u a) (v a)) → ∀ φ,
      sharpClassSat V.mem I u φ ↔ sharpClassSat V.mem I v φ

structure groundGood (V : ZFCModel.{0}) (B : V.obj) (J : V.obj → Prop) : Prop where
  ord : ∀ i, J i → V.Ordinal i
  blocks : longBlocks V J
  good : goodAt V (sharpLiteralConstructible V B) J (fun x => x = B)
  cuts : ∀ i, J i → (¬∃ j, V.mem j i ∧ i = V.succ j) →
    V.sub B i → ∃ X, relativeLast V (sharpMarkedDefBase V B) i X ∧
      classElementary V.mem (fun z => V.mem z X) (sharpLiteralConstructible V B)
  limits : ∀ i, J i → ¬∃ j, V.mem j i ∧ i = V.succ j

def hasMarkedTails (V : ZFCModel.{0}) :=
  ∀ B b, V.Ordinal b → V.sub B b → ∃ J, groundGood V B J

theorem groundGood.permutation (h : groundGood V B J) (j : J i) (a : V.mem α i) (b : V.mem β i)
    {n : Nat} {s t : Fin n → V.obj} (l : later V J i s) (r : later V J i t) :
    ordMove V B α β (varies V i (fun z => z = B) s t) := by
  refine ⟨h.good i j n s t l r,.inl ⟨rfl,.inl rfl⟩,.inl ⟨rfl,.inr a⟩,
    .inl ⟨rfl,.inr b⟩,?_⟩
  exact fun _ m => .inl ⟨rfl,.inr ((h.ord _ j).1 _ a _ m)⟩

theorem later.old {n : Nat} {w : Fin n → (extension M g).obj}
    (l : later (extension M g) (checkedTail M g J k) (check M g i) w) :
    ∃ s : Fin n → V.obj, later V J i s ∧ ∀ j, check M g (s j) = w j := by
  choose s j _ e using fun a => l.1 a |>.1
  let u := checkInclusion M g
  refine ⟨s,⟨fun a => ⟨j a,?_⟩,?_⟩,e⟩
  · intro p
    exact (l.1 a).2 (by erw [← e a]; exact (u.mem _ _).mpr p)
  intro a b ab
  apply (u.mem _ _).mp
  have m := l.2 a b ab
  erw [← e a,← e b] at m
  exact m

end IU13B2.Dyadic.InternalTree.Loom
