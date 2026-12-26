import IU17141.Packing

/-! The oriented triangles in the given sphere. No realization or manifold
properties are imposed beyond the original fields. -/
namespace PlanarHost

universe u
open SimpleGraph
variable {V : Type u} {G : SimpleGraph V} {a b c : V}

structure PackingData (G : SimpleGraph V) (a b c : V) where
  connected : G.Connected
  euler : Nat.card G.edgeSet + 6 = 3 * Nat.card V
  t : V → V → V → Prop
  outer : t a b c
  cyclic : ∀ x y z, t x y z → t y z x
  edge : ∀ x y z, t x y z → G.Adj x y
  unique : ∀ x y, G.Adj x y → ∃! z, t x y z
  dual : ∀ P : V → V → Prop, (∀ x y, P x y ↔ P y x) →
      (∀ x y z, t x y z → (P x y ↔ P y z)) →
      ∀ x y z w, G.Adj x y → G.Adj z w → (P x y ↔ P z w)

theorem Sphere.packingData (s : Sphere G a b c) : Nonempty (PackingData G a b c) := by
  obtain ⟨t,o,r,e,u',d⟩ := s.faces
  exact ⟨⟨s.connected,s.euler,t,o,r,e,u',d⟩⟩

namespace PackingData
variable (P : PackingData G a b c)

noncomputable def third (d : G.Dart) := (P.unique _ _ d.adj).exists.choose

theorem third_face (d : G.Dart) : P.t d.fst d.snd (P.third d) :=
  (P.unique _ _ d.adj).exists.choose_spec

theorem third_eq (d : G.Dart) {z : V} (h : P.t d.fst d.snd z) : P.third d = z :=
  (P.unique _ _ d.adj).unique (P.third_face d) h

private noncomputable def step (d : G.Dart) : G.Dart :=
  ⟨(d.snd,P.third d), P.edge _ _ _ (P.cyclic _ _ _ (P.third_face d))⟩

private theorem step_third (d : G.Dart) : P.third (P.step d) = d.fst :=
  P.third_eq _ (P.cyclic _ _ _ (P.third_face d))

private theorem step_three (d : G.Dart) : P.step (P.step (P.step d)) = d := by
  apply Dart.ext
  apply Prod.ext
  · exact P.step_third d
  · exact P.step_third (P.step d)

noncomputable def rot : Equiv.Perm G.Dart :=
  ⟨P.step, P.step ∘ P.step, P.step_three, P.step_three⟩

@[simp] theorem rot_fst (d : G.Dart) : (P.rot d).fst = d.snd := rfl

theorem rot_face (d : G.Dart) : P.t d.fst d.snd (P.rot d).snd := P.third_face d

@[simp] theorem rot_three (d : G.Dart) : P.rot (P.rot (P.rot d)) = d :=
  P.step_three d

@[simp] theorem rot_two_snd (d : G.Dart) : (P.rot (P.rot d)).snd = d.fst :=
  P.step_third d

def Outer (_P : PackingData G a b c) (x y z : V) : Prop :=
  (x = a ∧ y = b ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨ (x = c ∧ y = a ∧ z = b)

def Boundary (_P : PackingData G a b c) (x : V) : Prop := x = a ∨ x = b ∨ x = c

end PackingData
end PlanarHost
