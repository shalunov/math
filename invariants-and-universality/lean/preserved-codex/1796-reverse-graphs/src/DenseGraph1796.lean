import GraphRecovery1796

noncomputable section
namespace IU1796.ReverseGraphs
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.OrdinaryGroups IU1796.WordHost
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u v w
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
  {m : Interpretation G K fixedTheta}

variable {X : Type v} {D : Type w} {F U : SetObj.{u}}
  {V : Trace M (Color K) → SetObj.{u}}

/-- The key domain here is literally the ordinal axis. -/
theorem color_domain (M : Hull.{u}) :
    Trace M (Color K) = Trace M K.{u}.ord.ToType := rfl

/-- Recover the enumeration without a presentation of the ambient group.
The names A and L have ordinal and Raw.label keys respectively. -/
theorem dense_graph [Group X] [TopologicalSpace X] [Group D] [TopologicalSpace D]
    (l : Linked H m) (a : Axis M K.ord) (c : ChangeKeys G K.ord) (k : Access G (Color K))
    (raw : X → W.{u}) (o : ∀ x, Own M (raw x))
    (f : D →* X) (emb : IsEmbedding f) (dense : DenseRange f)
    (d : Trace M (Color K) → D) (onto : Function.Surjective d)
    (hF : F ∈ extension H)
    (e : Edges F (ordinalKey M K.ord) (fun i => OrdinaryGroups.read H (raw (f (d i))))) :
    ∃ A L : W.{u}, F.Equiv (OrdinaryGroups.read H A) ∧ OrdList G K.ord A ∧
      Own M L ∧ IU1794.Extension.Reads G (Color K) L ∧
      GroupDiagram.ReadsDense G K raw f d L ∧
      ∀ i : Trace M (Color K), Own M (Raw.read L i.val) ∧
        (OrdinaryGroups.read H (Raw.read L i.val)).Equiv
          (OrdinaryGroups.read H (raw (f (d i)))) := by
  obtain ⟨A,L,r,b,w,t,g⟩ := graph_readback l a c k hF e
  exact ⟨A,L,r,b,w,t,⟨emb,dense,onto,w,fun i =>
    ((g i).2.2.1 _ (o (f (d i)))).mpr (.refl _)⟩,fun i => ⟨(g i).1,(g i).2.1⟩⟩

/-- The values of U are ordinary sets. No prior family of names for them
is required. Membership is also characterized from U alone. -/
theorem neighborhood_graph (l : Linked H m) (a : Axis M K.ord)
    (c : ChangeKeys G K.ord) (k : Access G (Color K))
    (raw : X → W.{u}) (o : ∀ x, Own M (raw x))
    (hU : U ∈ extension H) (e : Edges U (ordinalKey M K.ord) V) :
    ∃ A B : W.{u}, U.Equiv (OrdinaryGroups.read H A) ∧ OrdList G K.ord A ∧
      Own M B ∧ IU1794.Extension.Reads G (Color K) B ∧
      ∀ i : Trace M (Color K), Own M (Raw.read B i.val) ∧
        (OrdinaryGroups.read H (Raw.read B i.val)).Equiv (V i) ∧
        (∀ x, In G (raw x) (Raw.read B i.val) ↔ OrdinaryGroups.read H (raw x) ∈ V i) ∧
        ∀ x, In G (raw x) (Raw.read B i.val) ↔
          ∃ Y : SetObj.{u}, pairSet (ordinalKey M K.ord i) Y ∈ U ∧
            OrdinaryGroups.read H (raw x) ∈ Y := by
  obtain ⟨A,B,r,b,w,t,g⟩ := graph_readback l a c k hU e
  refine ⟨A,B,r,b,w,t,fun i => ⟨(g i).1,(g i).2.1,fun x => (g i).2.2.2 _ (o x),?_⟩⟩
  intro x
  have at_i := e.read (key_distinct l a) i
  rw [(g i).2.2.2 _ (o x)]
  exact ⟨fun h => ⟨V i,(at_i _).mpr (.refl _),h⟩,
    fun ⟨Y,p,h⟩ => (PSet.Mem.congr_right ((at_i Y).mp p)).mp h⟩

/-- Each reconstruction is available separately on the same club.
In particular the enumeration theorem needs no neighborhood graph. -/
theorem reverse_graphs :
    ∀ᶠ M in club, ∀ H : FilterOn M Cube.Condition.{u}, ∀ G : Generic M C.{u},
      ∀ m : Interpretation G K fixedTheta, Linked H m →
      (∀ (X : Type v) [Group X] [TopologicalSpace X] (D : Type w) [Group D] [TopologicalSpace D]
        (raw : X → W.{u}), (∀ x, Own M (raw x)) →
        ∀ f : D →* X, IsEmbedding f → DenseRange f →
        ∀ d : Trace M (Color K) → D, Function.Surjective d →
        ∀ F ∈ extension H,
          Edges F (ordinalKey M K.ord) (fun i => OrdinaryGroups.read H (raw (f (d i)))) →
          ∃ L : W.{u}, Own M L ∧ IU1794.Extension.Reads G (Color K) L ∧
            GroupDiagram.ReadsDense G K raw f d L) ∧
      ∀ (X : Type v) (raw : X → W.{u}), (∀ x, Own M (raw x)) →
        ∀ U ∈ extension H, ∀ V : Trace M (Color K) → SetObj.{u},
          Edges U (ordinalKey M K.ord) V →
          ∃ B : W.{u}, Own M B ∧ IU1794.Extension.Reads G (Color K) B ∧
            ∀ i : Trace M (Color K), Own M (Raw.read B i.val) ∧
              ∀ x, In G (raw x) (Raw.read B i.val) ↔ OrdinaryGroups.read H (raw x) ∈ V i := by
  filter_upwards [graph_closure K.{u}.ord] with M t H G m l
  obtain ⟨c,k⟩ := t.2 G
  constructor
  · intro X _ _ D _ _ raw o f emb dense d onto F hF e
    obtain ⟨_,L,_,_,w,r,j,_⟩ := dense_graph l t.1 c k raw o f emb dense d onto hF e
    exact ⟨L,w,r,j⟩
  · intro X raw o U hU V e
    obtain ⟨_,B,_,_,w,r,j⟩ := neighborhood_graph l t.1 c k raw o hU e
    exact ⟨B,w,r,fun i => ⟨(j i).1,(j i).2.2.1⟩⟩

end IU1796.ReverseGraphs
