module

public import RootDecoder
public import HostCoverage

@[expose] public section

universe u
open scoped Cardinal

namespace IU.Root

/-- Use subsets of one carrier to bound the collection of graphs in the same universe. -/
structure GraphCode (b : Cardinal.{u}) where
  verts : Set b.out
  graph : SimpleGraph verts

instance (b : Cardinal.{u}) : Preorder (GraphCode b) where
  le A B := Nonempty (A.graph ↪g B.graph)
  le_refl _ := ⟨SimpleGraph.Embedding.refl⟩
  le_trans _ _ _ := fun ⟨f⟩ ⟨g⟩ => ⟨g.comp f⟩

variable {V W : Type u} {b : Cardinal.{u}}

noncomputable def choiceBounded (h : Cardinal.mk V ≤ b) : V ↪ b.out :=
  Classical.choice (Cardinal.le_def V b.out |>.mp (by simpa using h))

noncomputable def equivBounded (h : Cardinal.mk V ≤ b) :
    V ≃ Set.range (choiceBounded h) :=
  Equiv.ofInjective _ (choiceBounded h).injective

noncomputable def GraphCode.ofGraph (G : SimpleGraph V) (h : Cardinal.mk V ≤ b) :
    GraphCode b :=
  ⟨Set.range (choiceBounded h), G.map (equivBounded h)⟩

noncomputable def GraphCode.normalIso (G : SimpleGraph V) (h : Cardinal.mk V ≤ b) :
    G ≃g (GraphCode.ofGraph G h).graph :=
  SimpleGraph.Iso.map (equivBounded h) G

theorem valency_iso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (x : V) :
    valency G x = valency H (f x) := by
  rw [valency, valency, ← f.image_neighborSet]
  exact (Cardinal.mk_image_eq f.injective).symm

structure PointedCode (b : Cardinal.{u}) where
  base : GraphCode b
  root : base.verts

def RootedValEmb (X Y : PointedCode b) : Prop :=
  ∃ f : X.base.graph ↪g Y.base.graph, f X.root = Y.root ∧
    PreservesValency X.base.graph Y.base.graph f

noncomputable def PointedCode.ofGraph (G : SimpleGraph V) (v : V)
    (h : Cardinal.mk V ≤ b) : PointedCode b :=
  ⟨GraphCode.ofGraph G h, GraphCode.normalIso G h v⟩

#print axioms IU.Root.GraphCode.normalIso
#print axioms IU.Root.valency_iso

end IU.Root
