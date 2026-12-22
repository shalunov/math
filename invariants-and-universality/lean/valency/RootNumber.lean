module

public import ForkFunctor
public import GraphCode

@[expose] public section

universe u
open scoped Cardinal

namespace IU.Root

variable {I : Type u} [Nonempty I]

/-- A family of actual cardinal scales with supremum `κ`. No power or regularity assumption. -/
structure Scales (I : Type u) (κ : Cardinal.{u}) (b : I → Cardinal.{u}) : Prop where
  lambdaInfinite : ℵ₀ ≤ κ
  infinite : ∀ i, ℵ₀ ≤ b i
  below : ∀ i, b i < κ
  indexSmall : ∀ i, Cardinal.mk I ≤ b i
  cofinal : (⨆ i, b i) = κ

variable {κ : Cardinal.{u}} {b : I → Cardinal.{u}}

abbrev Tuple (b : I → Cardinal.{u}) := ∀ i, GraphCode (b i)

theorem GraphCode.cardVertsLe {c : Cardinal.{u}} (A : GraphCode c) :
    Cardinal.mk A.verts ≤ c :=
  (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_out c)

abbrev Pad (b : I → Cardinal.{u}) (i : I) := (b i).out

private theorem padInfinite (s : Scales I κ b) (i : I) :
    ℵ₀ ≤ Cardinal.mk (Pad b i) :=
  (s.infinite i).trans_eq (Cardinal.mk_out _).symm

private theorem tupleVertsLe (X : Tuple b) (i : I) :
    Cardinal.mk (X i).verts ≤ Cardinal.mk (Pad b i) :=
  (X i).cardVertsLe.trans_eq (Cardinal.mk_out _).symm

theorem packedCard (s : Scales I κ b) (X : Tuple b) :
    Cardinal.mk (RootFork (fun i => (X i).verts) (Pad b)) = κ := by
  refine fork_cardinality (fun i => (X i).graph) (Pad b) κ s.lambdaInfinite
    ((s.indexSmall Classical.ofNonempty).trans (s.below Classical.ofNonempty).le)
    (padInfinite s) (tupleVertsLe X) ?_
  simp only [Pad, Cardinal.mk_out, s.cofinal]

noncomputable def pack (s : Scales I κ b) (X : Tuple b) : PointedCode κ :=
  PointedCode.ofGraph (forkGraph (fun i => (X i).graph) (Pad b)) none (packedCard s X).le

noncomputable def packIso (s : Scales I κ b) (X : Tuple b) :
    forkGraph (fun i => (X i).graph) (Pad b) ≃g (pack s X).base.graph :=
  GraphCode.normalIso _ (packedCard s X).le

/-- The direct construction is a rooted valency-preserving embedding upstairs. -/
theorem packUpper (s : Scales I κ b) {X Y : Tuple b} (h : X ≤ Y) :
    RootedValEmb (pack s X) (pack s Y) := by
  classical
  let maps : ∀ i, (X i).graph ↪g (Y i).graph := fun i => Classical.choice (h i)
  let f := forkMap (P := Pad b) maps
  let eX := packIso s X
  let eY := packIso s Y
  refine ⟨eY.toEmbedding.comp (f.comp eX.symm.toEmbedding), ?_, ?_⟩
  · change eY (f (eX.symm (eX none))) = eY none
    rw [eX.symm_apply_apply]
    rfl
  · intro x
    exact (valency_iso eX.symm x).trans
      ((forkMap_preservesValency (P := Pad b) maps (padInfinite s)
        (tupleVertsLe X) (tupleVertsLe Y) (eX.symm x)).trans (valency_iso eY _))

/-- One host root supplies a single tuple of decoded hosts. A wrong-sized root gets defaults. -/
noncomputable def read (s : Scales I κ b) (Y : PointedCode κ) : Tuple b := by
  classical
  exact fun i =>
    if h : valency Y.base.graph Y.root ≤ b i then
      GraphCode.ofGraph (rootDecode Y.base.graph Y.root (b i))
        (mk_rootVertex_le _ _ _ (s.infinite i) h)
    else
      ⟨∅, ⊥⟩

/-- A root image in any pointed host supplies all coordinates. Hosts are not globally capped. -/
theorem packLower (s : Scales I κ b) {X : Tuple b} {Y : PointedCode κ}
    (h : RootedValEmb (pack s X) Y) : X ≤ read s Y := by
  classical
  obtain ⟨f, hroot, hval⟩ := h
  let e := packIso s X
  let G : ∀ i, SimpleGraph ((X i).verts) := fun i => (X i).graph
  let F : forkGraph G (Pad b) ↪g Y.base.graph := f.comp e.toEmbedding
  have hFroot : F none = Y.root := hroot
  have hFval : PreservesValency (forkGraph G (Pad b)) Y.base.graph F :=
    fun v => (valency_iso e v).trans (hval (e v))
  have hall := simultaneousReadout G (forkGraph G (Pad b)) Y.base.graph F hFval b none
    (hub _ _) (intoForkOriginal G (Pad b)) s.infinite
    (fun i => (fork_root_valency G (Pad b)).trans_le (s.indexSmall i))
    (fun i => (fork_vertex_valency G (Pad b) i none
      (padInfinite s i) (tupleVertsLe X i)).trans (Cardinal.mk_out _))
    (fork_adj_root_hub G (Pad b)) (fork_original_not_root G (Pad b))
    (fork_adj_hub_original G (Pad b))
  intro i
  have hv : valency Y.base.graph Y.root ≤ b i := by
    rw [← hFroot, ← hFval none, fork_root_valency]
    exact s.indexSmall i
  rcases (show Cardinal.mk (RootVertex Y.base.graph Y.root (b i)) ≤ b i ∧
      Nonempty (G i ↪g rootDecode Y.base.graph Y.root (b i)) from
      hFroot ▸ hall i) with ⟨_, ⟨g⟩⟩
  change Nonempty ((X i).graph ↪g (read s Y i).graph)
  unfold read
  rw [dite_eq_left hv]
  exact ⟨(GraphCode.normalIso _ _).toEmbedding.comp g⟩

theorem packSize (s : Scales I κ b) (X : Tuple b) :
    Cardinal.mk (pack s X).base.verts = κ :=
  (Cardinal.mk_congr (packIso s X).toEquiv).symm.trans (packedCard s X)

theorem packDegree (s : Scales I κ b) (X : Tuple b) (x : (pack s X).base.verts) :
    valency (pack s X).base.graph x < κ := by
  let e := packIso s X
  rw [← e.apply_symm_apply x, ← valency_iso e]
  rcases e.symm x with (_ | ⟨i,y⟩)
  · rw [fork_root_valency]
    exact (s.indexSmall Classical.ofNonempty).trans_lt (s.below Classical.ofNonempty)
  · rw [fork_vertex_valency _ _ _ _ (padInfinite s i) (tupleVertsLe X i), Cardinal.mk_out]
    exact s.below i

theorem rootedUnsubdividedCover (s : Scales I κ b) (c : Cardinal.{u}) :
    Order.cof (Tuple b) ≤ c ↔
      CofinalAt (fun (X : Tuple b) (Y : PointedCode κ) => RootedValEmb (pack s X) Y) c := by
  rw [orderCof_le_iff_cofinalAt]
  exact ⟨
    cofinalAt_of_coding id (pack s) (fun _ _ h => packUpper s h) c,
    cofinalAt_of_coding id (read s) (fun _ _ h => packLower s h) c⟩

#print axioms packUpper
#print axioms packLower
#print axioms packSize
#print axioms packDegree
#print axioms rootedUnsubdividedCover

end IU.Root
