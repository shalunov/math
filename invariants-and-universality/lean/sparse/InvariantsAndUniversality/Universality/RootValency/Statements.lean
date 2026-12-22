module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Cardinal.Cofinality.Basic

@[expose] public section

universe u
open scoped Cardinal

namespace IU.Root

variable {V W : Type u} {I : Type u}
/-- Cardinal valency, without the locally finite assumption of `SimpleGraph.degree`. -/
def valency (G : SimpleGraph V) (v : V) : Cardinal.{u} :=
  Cardinal.mk (G.neighborSet v)

/-- Exact ambient valency, not equality with the number of neighbors inside the image. -/
def PreservesValency (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop :=
  ∀ x, valency G x = valency H (f x)

/-- The stronger local coverage property, kept separate from cardinal equality. -/
def FillsStar (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (x : V) : Prop :=
  f '' G.neighborSet x = H.neighborSet (f x)


/-- A cardinal-bounded cover for a relation; no assumption of endomorphism or preorder. -/
def CofinalAt {X Y : Type u} (R : X → Y → Prop) (c : Cardinal.{u}) : Prop :=
  ∃ S : Set Y, Cardinal.mk S ≤ c ∧ ∀ x, ∃ y ∈ S, R x y


/-- Use subsets of one carrier to bound the collection of graphs in the same universe. -/
structure GraphCode (b : Cardinal.{u}) where
  verts : Set b.out
  graph : SimpleGraph verts

instance (b : Cardinal.{u}) : Preorder (GraphCode b) where
  le A B := Nonempty (A.graph ↪g B.graph)
  le_refl _ := ⟨SimpleGraph.Embedding.refl⟩
  le_trans _ _ _ := fun ⟨f⟩ ⟨g⟩ => ⟨g.comp f⟩


structure PointedCode (b : Cardinal.{u}) where
  base : GraphCode b
  root : base.verts

def RootedValEmb (X Y : PointedCode b) : Prop :=
  ∃ f : X.base.graph ↪g Y.base.graph, f X.root = Y.root ∧
    PreservesValency X.base.graph Y.base.graph f


/-- A family of actual cardinal scales with supremum `κ`. No power or regularity assumption. -/
structure Scales (I : Type u) (κ : Cardinal.{u}) (b : I → Cardinal.{u}) : Prop where
  lambdaInfinite : ℵ₀ ≤ κ
  infinite : ∀ i, ℵ₀ ≤ b i
  below : ∀ i, b i < κ
  indexSmall : ∀ i, Cardinal.mk I ≤ b i
  cofinal : (⨆ i, b i) = κ


abbrev Tuple (b : I → Cardinal.{u}) := ∀ i, GraphCode (b i)


/-- Internal hosts retain the cap, unlike the lower-bound read-out. -/
def CappedPointed (κ : Cardinal.{u}) :=
  {Y : PointedCode κ // ∀ y, valency Y.base.graph y < κ}



/-- The simultaneous result at the entire rooted unsubdivided induced scope. -/
def RootedInducedResult {I : Type u} {κ : Cardinal.{u}} {b : I → Cardinal.{u}}
    (packing : Tuple b → PointedCode κ) : Prop :=
    (∀ X : Tuple b, Cardinal.mk (packing X).base.verts = κ ∧
      (packing X).base.graph.Connected ∧ (packing X).base.graph.radius = 2 ∧
      ∀ x, valency (packing X).base.graph x < κ) ∧
    (∀ c : Cardinal.{u}, Order.cof (Tuple b) ≤ c ↔
      CofinalAt (fun (X : Tuple b) (Y : CappedPointed κ) =>
        RootedValEmb (packing X) Y.1) c) ∧
    (∀ c : Cardinal.{u}, Order.cof (Tuple b) ≤ c ↔
      CofinalAt (fun (X : Tuple b) (Y : PointedCode κ) =>
        RootedValEmb (packing X) Y) c)

/-- Published singular-cardinal root question: input is an actual cofinal set of cardinals. -/
def RootedInducedChallenge : Prop :=
  ∀ (κ : Cardinal.{u}), κ.IsSingular →
  ∀ (S : Set Cardinal.{u}),
    (∀ i ∈ S, ℵ₀ ≤ i) →
    (∀ i ∈ S, i < κ) →
    (∀ i ∈ S, Cardinal.mk S ≤ Cardinal.lift.{u+1} i) →
    (∀ d < κ, ∃ i ∈ S, d ≤ i) →
    ∃ (J : Type u) (e : J ≃ S)
      (packing : Tuple (fun i : J => (e i).1) → PointedCode κ), RootedInducedResult packing

end IU.Root
