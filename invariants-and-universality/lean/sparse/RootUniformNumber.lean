module

public import UniformMap
public import SingularOneTwo

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root

variable {I : Type u} [Nonempty I] {κ : Cardinal.{u}} {b : I → Cardinal.{u}}

noncomputable abbrev rawUniform (n : ℕ) (X : Tuple b) := UniformSubdivision.graph (rawFork X) n

theorem rawUniformCard (n : ℕ) (s : Scales I κ b) (X : Tuple b) :
    Cardinal.mk (UniformVertex (rawFork X) n) = κ := by
  rw [UniformSubdivision.mk_uniformVertex,packedCard s X]
  rw [packedCard s X]
  exact s.lambdaInfinite

noncomputable def packUniform (n : ℕ) (s : Scales I κ b) (X : Tuple b) : PointedCode κ :=
  PointedCode.ofGraph (rawUniform n X) (.inl none) (rawUniformCard n s X).le

noncomputable def packUniformIso (n : ℕ) (s : Scales I κ b) (X : Tuple b) :
    rawUniform n X ≃g (packUniform n s X).base.graph :=
  GraphCode.normalIso _ (rawUniformCard n s X).le

theorem packUniformSize (n : ℕ) (s : Scales I κ b) (X : Tuple b) :
    Cardinal.mk (packUniform n s X).base.verts = κ :=
  (Cardinal.mk_congr (packUniformIso n s X).toEquiv).symm.trans (rawUniformCard n s X)

theorem packUniformConnected (n : ℕ) (s : Scales I κ b) (X : Tuple b) :
    (packUniform n s X).base.graph.Connected :=
  SimpleGraph.Connected.map (packUniformIso n s X).toHom (packUniformIso n s X).surjective
    (UniformSubdivision.connected (rawFork X) n (fork_connected (fun i => (X i).graph) (Pad b)))

theorem packUniformDegree (n : ℕ) (s : Scales I κ b) (X : Tuple b)
    (y : (packUniform n s X).base.verts) :
    valency (packUniform n s X).base.graph y < κ := by
  let e := packUniformIso n s X
  rw [valency_iso e.symm]
  cases e.symm y with
  | inl v =>
    rw [UniformSubdivision.old_valency,valency_iso (packIso s X)]
    exact packDegree s X _
  | inr p =>
    obtain ⟨a,i⟩ := p
    rw [UniformSubdivision.mid_valency]
    exact (show (2 : Cardinal.{u}) < ℵ₀ by simp).trans_le s.lambdaInfinite

theorem packUniformUpper (n : ℕ) (s : Scales I κ b) {X Y : Tuple b} (h : X ≤ Y) :
    RootedIsoValEmb (packUniform n s X) (packUniform n s Y) := by
  classical
  let maps : ∀ i, (X i).graph ↪g (Y i).graph := fun i => Classical.choice (h i)
  let f := forkMap (P := Pad b) maps
  have hval : PreservesValency (rawFork X) (rawFork Y) f := forkMap_preservesValency maps
    (fun i => (s.infinite i).trans_eq (Cardinal.mk_out _).symm)
    (fun i => (X i).cardVertsLe.trans_eq (Cardinal.mk_out _).symm)
    (fun i => (Y i).cardVertsLe.trans_eq (Cardinal.mk_out _).symm)
  let eX := packUniformIso n s X
  let eY := packUniformIso n s Y
  let F := UniformSubdivision.embedding f n
  refine ⟨eY.toEmbedding.comp (F.comp eX.symm.toEmbedding), ?_, ?_, ?_⟩
  · change eY (F (eX.symm (eX (.inl none)))) = eY (.inl none)
    rw [eX.symm_apply_apply]
    rfl
  · intro x
    exact (valency_iso eX.symm x).trans
      ((UniformSubdivision.embedding_valency f hval n _).trans (valency_iso eY _))
  · intro x y
    exact (preservesEDist_of_iso eY _ _).trans
      ((UniformSubdivision.embedding_isometric f (forkMap_preservesEDist maps) n _ _).trans
        (preservesEDist_of_iso eX.symm x y))

noncomputable def readUniform (n : ℕ) (s : Scales I κ b) (Y : PointedCode κ) : Tuple b := by
  classical
  exact fun i =>
    if h : valency Y.base.graph Y.root ≤ b i then
      GraphCode.ofGraph (corridorRootDecode Y.base.graph (n+1) Y.root (b i))
        (mk_corridorRootVertex_le _ _ _ _ (s.infinite i) h)
    else
      ⟨∅, ⊥⟩

theorem packUniformLower (n : ℕ) (s : Scales I κ b) {X : Tuple b} {Y : PointedCode κ}
    (h : RootedIsoValEmb (packUniform n s X) Y) : X ≤ readUniform n s Y := by
  classical
  obtain ⟨f,hroot,hval,hi⟩ := h
  let e := packUniformIso n s X
  let F : rawUniform n X ↪g Y.base.graph := f.comp e.toEmbedding
  have hFroot : F (.inl none) = Y.root := hroot
  have hFval : PreservesValency (rawUniform n X) Y.base.graph F :=
    fun v => (valency_iso e v).trans (hval (e v))
  have hFi : PreservesEDist (rawUniform n X) Y.base.graph F :=
    fun v w => (hi (e v) (e w)).trans (preservesEDist_of_iso e v w)
  intro i
  have hv : valency Y.base.graph Y.root ≤ b i := by
    rw [← hFroot,← hFval (.inl none),UniformSubdivision.old_valency,fork_root_valency]
    exact s.indexSmall i
  let G : ∀ i, SimpleGraph ((X i).verts) := fun i => (X i).graph
  have ha : valency (rawFork X) (hub _ (Pad b) i) = b i := by
    change valency (forkGraph G (Pad b)) (some ⟨i,none⟩) = _
    rw [fork_vertex_valency G (Pad b) i none ((s.infinite i).trans_eq (Cardinal.mk_out _).symm)
      ((X i).cardVertsLe.trans_eq (Cardinal.mk_out _).symm), Cardinal.mk_out]
  have hex : Nonempty ((X i).graph ↪g corridorRootDecode Y.base.graph (n+1) (F (.inl none)) (b i)) :=
    ⟨intoCorridorRootDecode (X i).graph (UniformSubdivision.realization (rawFork X) n)
      (intoForkOriginal G (Pad b) i) Y.base.graph F hFval hFi none (hub _ _ i) (b i)
      (fork_adj_root_hub G (Pad b) i) ha (fork_adj_hub_original G (Pad b) i)⟩
  rw [hFroot] at hex
  obtain ⟨g⟩ := hex
  change Nonempty ((X i).graph ↪g (readUniform n s Y i).graph)
  unfold readUniform
  rw [dite_eq_left hv]
  exact ⟨(GraphCode.normalIso _ _).toEmbedding.comp g⟩

/-- The full rooted joint count at all finite subdivision lengths n+2. -/
theorem uni_val_root_uniform_isometric (n : ℕ) (s : Scales I κ b) :
    RootedIsoCount (packUniform n s) := by
  refine ⟨fun X => ⟨packUniformSize n s X,packUniformConnected n s X,packUniformDegree n s X⟩,?_,?_⟩
  · intro c
    rw [orderCof_le_iff_cofinalAt]
    exact ⟨cofinalAt_of_coding id (fun X => ⟨packUniform n s X,packUniformDegree n s X⟩)
      (fun _ _ h => packUniformUpper n s h) c,
      cofinalAt_of_coding id (fun Y => readUniform n s Y.1) (fun _ _ h => packUniformLower n s h) c⟩
  · intro c
    rw [orderCof_le_iff_cofinalAt]
    exact ⟨cofinalAt_of_coding id (packUniform n s) (fun _ _ h => packUniformUpper n s h) c,
      cofinalAt_of_coding id (readUniform n s) (fun _ _ h => packUniformLower n s h) c⟩

/-- The rooted isometric statement of Edition VII, uni:val:root, for an
actual cofinal set at a singular cardinal and all fixed positive lengths. -/
theorem uni_val_root_singular_all_lengths (κ : Cardinal.{u}) (hSing : κ.IsSingular)
    (S : Set Cardinal.{u}) (hInf : ∀ i ∈ S, ℵ₀ ≤ i) (hBelow : ∀ i ∈ S, i < κ)
    (hIndex : ∀ i ∈ S, Cardinal.mk S ≤ Cardinal.lift.{u+1} i)
    (hCof : ∀ d < κ, ∃ i ∈ S, d ≤ i) :
    ∃ (J : Type u) (e : J ≃ S) (hJ : Nonempty J),
      letI := hJ
      ∃ s : Scales J κ (fun i : J => (e i).1),
        RootedIsoCount (pack s) ∧ (∀ X, (pack s X).base.graph.radius = 2) ∧
        ∀ n : ℕ, RootedIsoCount (packUniform n s) := by
  obtain ⟨J,e,hJ,s⟩ := singularScales κ hSing S hInf hBelow hIndex hCof
  let _ : Nonempty J := hJ
  obtain ⟨hgeo,hi,ha⟩ := uni_val_root_one_isometric s
  have h₁ : RootedIsoCount (pack s) :=
    ⟨fun X => ⟨(hgeo X).1,(hgeo X).2.1,(hgeo X).2.2.2⟩,hi,ha⟩
  exact ⟨J,e,hJ,s,h₁,fun X => (hgeo X).2.2.1,fun n => uni_val_root_uniform_isometric n s⟩

#print axioms uni_val_root_uniform_isometric
#print axioms uni_val_root_singular_all_lengths

end IU.Root
