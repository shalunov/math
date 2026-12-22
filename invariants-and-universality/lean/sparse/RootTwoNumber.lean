module

public import DoubleHostDecoder
public import ForkDistance
public import InvariantsAndUniversality.Universality.RootValency.RootRadiusNumber

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root

variable {V : Type u}
private theorem double_connected {G : SimpleGraph V} (hg : G.Connected) :
    (doubleSubdivision G).Connected := by
  obtain ⟨x,hx⟩ := G.connected_iff_exists_forall_reachable.mp hg
  apply (doubleSubdivision G).connected_iff_exists_forall_reachable.mpr
  refine ⟨.inl x,?_⟩
  rintro (y|e)
  · obtain ⟨q⟩ := hx y
    exact ⟨doubleWalk q⟩
  · obtain ⟨y,z,h,rfl⟩ := midpoint_repr e
    obtain ⟨q⟩ := hx y
    exact (doubleWalk q).reachable.trans (double_adj_mid_left h).reachable

def RootedIsoValEmb {κ : Cardinal.{u}} (X Y : PointedCode κ) : Prop :=
  ∃ f : X.base.graph ↪g Y.base.graph, f X.root = Y.root ∧
    PreservesValency X.base.graph Y.base.graph f ∧ PreservesEDist X.base.graph Y.base.graph f

variable {I : Type u} [Nonempty I] {κ : Cardinal.{u}} {b : I → Cardinal.{u}}

abbrev rawFork (X : Tuple b) := forkGraph (fun i => (X i).graph) (Pad b)
abbrev rawTwo (X : Tuple b) := doubleSubdivision (rawFork X)

theorem rawTwoCard (s : Scales I κ b) (X : Tuple b) :
    Cardinal.mk (DoubleVertex (rawFork X)) = κ := by
  rw [mk_doubleSubdivision, packedCard s X]
  rw [packedCard s X]
  exact s.lambdaInfinite

noncomputable def packTwo (s : Scales I κ b) (X : Tuple b) : PointedCode κ :=
  PointedCode.ofGraph (rawTwo X) (.inl none) (rawTwoCard s X).le

noncomputable def packTwoIso (s : Scales I κ b) (X : Tuple b) :
    rawTwo X ≃g (packTwo s X).base.graph :=
  GraphCode.normalIso _ (rawTwoCard s X).le

theorem packTwoSize (s : Scales I κ b) (X : Tuple b) :
    Cardinal.mk (packTwo s X).base.verts = κ :=
  (Cardinal.mk_congr (packTwoIso s X).toEquiv).symm.trans (rawTwoCard s X)

theorem packTwoConnected (s : Scales I κ b) (X : Tuple b) :
    (packTwo s X).base.graph.Connected :=
  SimpleGraph.Connected.map (packTwoIso s X).toHom (packTwoIso s X).surjective
    (double_connected (fork_connected (fun i => (X i).graph) (Pad b)))

theorem packTwoDegree (s : Scales I κ b) (X : Tuple b) (x : (packTwo s X).base.verts) :
    valency (packTwo s X).base.graph x < κ := by
  let e := packTwoIso s X
  have hv := valency_iso e.symm x
  rw [hv]
  cases he : e.symm x with
  | inl v =>
    rw [double_valency_old, valency_iso (packIso s X)]
    exact packDegree s X _
  | inr d =>
    rw [double_valency_mid]
    exact (show (2 : Cardinal.{u}) < ℵ₀ by simp).trans_le s.lambdaInfinite

omit [Nonempty I] in
private theorem fork_isoValUpper (s : Scales I κ b) {X Y : Tuple b} (h : X ≤ Y) :
    ∃ f : rawFork X ↪g rawFork Y, f none = none ∧
      PreservesValency (rawFork X) (rawFork Y) f ∧ PreservesEDist (rawFork X) (rawFork Y) f := by
  classical
  let maps : ∀ i, (X i).graph ↪g (Y i).graph := fun i => Classical.choice (h i)
  let f := forkMap (P := Pad b) maps
  exact ⟨f, rfl, forkMap_preservesValency maps
      (fun i => (s.infinite i).trans_eq (Cardinal.mk_out _).symm)
      (fun i => (X i).cardVertsLe.trans_eq (Cardinal.mk_out _).symm)
      (fun i => (Y i).cardVertsLe.trans_eq (Cardinal.mk_out _).symm),
    forkMap_preservesEDist maps⟩

theorem packTwoUpper (s : Scales I κ b) {X Y : Tuple b} (h : X ≤ Y) :
    RootedIsoValEmb (packTwo s X) (packTwo s Y) := by
  obtain ⟨f, hroot, hval, hedist⟩ := fork_isoValUpper s h
  let eX := packTwoIso s X
  let eY := packTwoIso s Y
  let F := doubleEmbedding f
  refine ⟨eY.toEmbedding.comp (F.comp eX.symm.toEmbedding), ?_, ?_, ?_⟩
  · change eY (Sum.map f f.mapEdgeSet (eX.symm (eX (.inl none)))) = eY (.inl none)
    rw [eX.symm_apply_apply, Sum.map_inl, hroot]
  · intro x
    exact (valency_iso eX.symm x).trans
      ((double_preservesValency f hval (eX.symm x)).trans (valency_iso eY _))
  · intro x y
    exact (preservesEDist_of_iso eY _ _).trans
      ((doubleEmbedding_preservesEDist f hedist _ _).trans (preservesEDist_of_iso eX.symm x y))

noncomputable def readTwo (s : Scales I κ b) (Y : PointedCode κ) : Tuple b := by
  classical
  exact fun i =>
    if h : valency Y.base.graph Y.root ≤ b i then
      GraphCode.ofGraph (twoRootDecode Y.base.graph Y.root (b i))
        (mk_twoRootVertex_le _ _ _ (s.infinite i) h)
    else
      ⟨∅, ⊥⟩

theorem packTwoLower (s : Scales I κ b) {X : Tuple b} {Y : PointedCode κ}
    (h : RootedIsoValEmb (packTwo s X) Y) : X ≤ readTwo s Y := by
  classical
  obtain ⟨f,hroot,hval,hi⟩ := h
  let e := packTwoIso s X
  let F : rawTwo X ↪g Y.base.graph := f.comp e.toEmbedding
  have hFroot : F (.inl none) = Y.root := hroot
  have hFval : PreservesValency (rawTwo X) Y.base.graph F :=
    fun v => (valency_iso e v).trans (hval (e v))
  have hFi : PreservesEDist (rawTwo X) Y.base.graph F :=
    fun v w => (hi (e v) (e w)).trans (preservesEDist_of_iso e v w)
  intro i
  have hv : valency Y.base.graph Y.root ≤ b i := by
    rw [← hFroot, ← hFval (.inl none), double_valency_old, fork_root_valency]
    exact s.indexSmall i
  let G : ∀ i, SimpleGraph ((X i).verts) := fun i => (X i).graph
  have ha : valency (rawFork X) (hub _ (Pad b) i) = b i := by
    change valency (forkGraph G (Pad b)) (some ⟨i,none⟩) = _
    rw [fork_vertex_valency G (Pad b) i none ((s.infinite i).trans_eq (Cardinal.mk_out _).symm)
      ((X i).cardVertsLe.trans_eq (Cardinal.mk_out _).symm), Cardinal.mk_out]
  have hex : Nonempty ((X i).graph ↪g twoRootDecode Y.base.graph (F (.inl none)) (b i)) :=
    ⟨intoTwoRootDecode (X i).graph (rawFork X) Y.base.graph (intoForkOriginal G (Pad b) i)
      F hFval hFi none (hub _ _ i) (b i) (fork_adj_root_hub G (Pad b) i) ha
      (fork_adj_hub_original G (Pad b) i)⟩
  rw [hFroot] at hex
  obtain ⟨g⟩ := hex
  change Nonempty ((X i).graph ↪g (readTwo s Y i).graph)
  unfold readTwo
  rw [dite_eq_left hv]
  exact ⟨(GraphCode.normalIso _ _).toEmbedding.comp g⟩

/-- Exact rooted isometric valency-preserving joint count for the entire
once-subdivided test family (printed L=2), in both arbitrary and capped hosts. -/
theorem uni_val_root_two_isometric (s : Scales I κ b) :
    (∀ X : Tuple b, Cardinal.mk (packTwo s X).base.verts = κ ∧
      (packTwo s X).base.graph.Connected ∧
      ∀ x, valency (packTwo s X).base.graph x < κ) ∧
    (∀ c : Cardinal.{u}, Order.cof (Tuple b) ≤ c ↔
      CofinalAt (fun (X : Tuple b) (Y : CappedPointed κ) => RootedIsoValEmb (packTwo s X) Y.1) c) ∧
    (∀ c : Cardinal.{u}, Order.cof (Tuple b) ≤ c ↔
      CofinalAt (fun (X : Tuple b) (Y : PointedCode κ) => RootedIsoValEmb (packTwo s X) Y) c) := by
  refine ⟨fun X => ⟨packTwoSize s X, packTwoConnected s X, packTwoDegree s X⟩, ?_, ?_⟩
  · intro c
    rw [orderCof_le_iff_cofinalAt]
    exact ⟨cofinalAt_of_coding id (fun X => ⟨packTwo s X, packTwoDegree s X⟩)
      (fun _ _ h => packTwoUpper s h) c,
      cofinalAt_of_coding id (fun Y => readTwo s Y.1) (fun _ _ h => packTwoLower s h) c⟩
  · intro c
    rw [orderCof_le_iff_cofinalAt]
    exact ⟨cofinalAt_of_coding id (packTwo s) (fun _ _ h => packTwoUpper s h) c,
      cofinalAt_of_coding id (readTwo s) (fun _ _ h => packTwoLower s h) c⟩

/-- The same rooted test class is globally isometric even before subdivision. -/
theorem packOneIsoUpper (s : Scales I κ b) {X Y : Tuple b} (h : X ≤ Y) :
    RootedIsoValEmb (pack s X) (pack s Y) := by
  obtain ⟨f, hroot, hval, hedist⟩ := fork_isoValUpper s h
  let eX := packIso s X
  let eY := packIso s Y
  refine ⟨eY.toEmbedding.comp (f.comp eX.symm.toEmbedding), ?_, ?_, ?_⟩
  · change eY (f (eX.symm (eX none))) = eY none
    rw [eX.symm_apply_apply,hroot]
  · intro x
    exact (valency_iso eX.symm x).trans ((hval _).trans (valency_iso eY _))
  · intro x y
    exact (preservesEDist_of_iso eY _ _).trans
      ((hedist _ _).trans (preservesEDist_of_iso eX.symm x y))

/-- Exact rooted isometric valency-preserving joint count before subdivision (L=1). -/
theorem uni_val_root_one_isometric (s : Scales I κ b) :
    (∀ X : Tuple b, Cardinal.mk (pack s X).base.verts = κ ∧
      (pack s X).base.graph.Connected ∧ (pack s X).base.graph.radius = 2 ∧
      ∀ x, valency (pack s X).base.graph x < κ) ∧
    (∀ c : Cardinal.{u}, Order.cof (Tuple b) ≤ c ↔
      CofinalAt (fun (X : Tuple b) (Y : CappedPointed κ) => RootedIsoValEmb (pack s X) Y.1) c) ∧
    (∀ c : Cardinal.{u}, Order.cof (Tuple b) ≤ c ↔
      CofinalAt (fun (X : Tuple b) (Y : PointedCode κ) => RootedIsoValEmb (pack s X) Y) c) := by
  refine ⟨fun X => ⟨packSize s X, packConnected s X, packRadius s X, packDegree s X⟩, ?_, ?_⟩
  · intro c
    rw [orderCof_le_iff_cofinalAt]
    exact ⟨cofinalAt_of_coding id (fun X => ⟨pack s X, packDegree s X⟩)
      (fun _ _ h => packOneIsoUpper s h) c,
      cofinalAt_of_coding id (fun Y => read s Y.1)
       (fun _ _ ⟨f,hr,hv,_⟩ => packLower s ⟨f,hr,hv⟩) c⟩
  · intro c
    rw [orderCof_le_iff_cofinalAt]
    exact ⟨cofinalAt_of_coding id (pack s) (fun _ _ h => packOneIsoUpper s h) c,
      cofinalAt_of_coding id (read s) (fun _ _ ⟨f,hr,hv,_⟩ => packLower s ⟨f,hr,hv⟩) c⟩

#print axioms uni_val_root_one_isometric
#print axioms uni_val_root_two_isometric

end IU.Root
