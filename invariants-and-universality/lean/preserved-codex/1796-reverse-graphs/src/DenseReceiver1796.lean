import DenseGraph1796

noncomputable section
namespace IU1796.ReverseGraphs
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.OrdinaryGroups IU1796.WordHost
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u v w
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
  {m : Interpretation G K fixedTheta}

open InvariantsUniversality.ModelHistory

/-- Evaluate the ordinary multiplication graph at three points by naming the
graph itself. The points need not come from a WTests carrier. -/
theorem product_graph {X : Type v} [Group X] (l : Linked H m) (raw : X → W.{u})
    (o : ∀ x, Own M (raw x)) (inj : Distinct (fun x => OrdinaryGroups.read H (raw x)))
    {P : SetObj.{u}} (hP : P ∈ extension H)
    (e : Edges P (both (fun x => OrdinaryGroups.read H (raw x))
      (fun x => OrdinaryGroups.read H (raw x)))
      (fun i => OrdinaryGroups.read H (raw (i.1 * i.2)))) :
    ∃ p : W.{u}, Own M p ∧ P.Equiv (OrdinaryGroups.read H p) ∧
      ∀ x y z, In G (GroupDiagram.triple (raw x) (raw y) (raw z)) p ↔ x * y = z := by
  obtain ⟨p,hp,r⟩ := (l.toChart.range l.code l.read l.faithful P).mp hP
  refine ⟨p,hp,r,fun x y z => ?_⟩
  have ab := m.laws.pairs _ (o x) _ (o y)
  have abc := m.laws.pairs _ ab _ (o z)
  have t := (l.toChart.pair ab (o z)).trans
    (pairSet_congr (l.toChart.pair (o x) (o y)) (.refl _))
  have v := (member l abc hp).symm.trans
    ((PSet.Mem.congr_left t).trans (PSet.Mem.congr_right r).symm)
  refine v.trans ((e.read (inj.both inj) (x,y) (OrdinaryGroups.read H (raw z))).trans ?_)
  exact ⟨fun h => (inj h).symm,fun h => h ▸ PSet.Equiv.refl _⟩

/-- Use three actual ordinary graphs in one extension. The hypotheses supply the
enumeration, the product, and the neighborhood basis. The existing readback
theorem produces the dense diagram with exactly these enumerated points. -/
theorem same_filter_readback :
    ∀ᶠ M in club, ∀ H : FilterOn M Cube.Condition.{u}, ∀ G : Generic M C.{u},
    ∀ m : Interpretation G K fixedTheta, Linked H m →
    ∀ (X : Type v) [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
      (D : Type w) [Group D] [TopologicalSpace D] (raw : X → W.{u}),
    (∀ x, Own M (raw x)) → Distinct (fun x => OrdinaryGroups.read H (raw x)) →
    ∀ f : D →* X, IsEmbedding f → DenseRange f →
    ∀ d : Trace M (Color K) → D, Function.Surjective d →
    ∀ F ∈ extension H,
    Edges F (ordinalKey M K.ord) (fun i => OrdinaryGroups.read H (raw (f (d i)))) →
    ∀ U ∈ extension H, ∀ V : Trace M (Color K) → SetObj.{u},
    Edges U (ordinalKey M K.ord) V →
    (𝓝 (1 : X)).HasBasis (fun _ : Trace M (Color K) => True)
      (fun i => {x | OrdinaryGroups.read H (raw x) ∈ V i}) →
    ∀ P ∈ extension H,
    Edges P (both (fun x => OrdinaryGroups.read H (raw x)) (fun x => OrdinaryGroups.read H (raw x)))
      (fun i => OrdinaryGroups.read H (raw (i.1 * i.2))) →
    ∃ p B L : W.{u}, P.Equiv (OrdinaryGroups.read H p) ∧
      IU1794.Extension.Reads G (Color K) B ∧ IU1794.Extension.Reads G (Color K) L ∧
      GroupDiagram.ReadsGroup G K raw p B (fun i => {x | OrdinaryGroups.read H (raw x) ∈ V i}) ∧
      GroupDiagram.ReadsDense G K raw f d L ∧
      (∃ Q : GroupDiagram.Data G K D, Q.d = d ∧ ∀ i,
        Q.U i = f ⁻¹' {x | OrdinaryGroups.read H (raw x) ∈ V i}) ∧
      ∀ T : Set GroupIdentity, SatisfiesGroupIdentities D T ↔ SatisfiesGroupIdentities X T := by
  filter_upwards [reverse_graphs.{u,v,w},GroupDiagram.readback.{u,v,w} (B := C.{u}) K]
    with M g recov H G m l X _ _ _ _ D _ _ raw o inj f emb dense d onto F hF a U hU V b basis P hP e
  obtain ⟨L,_,rl,hd⟩ := (g H G m l).1 X D raw o f emb dense d onto F hF a
  obtain ⟨B,hB,rb,test⟩ := (g H G m l).2 X raw o U hU V b
  obtain ⟨p,hp,r,mul⟩ := product_graph l raw o inj hP e
  have same (x y) : Same G (raw x) (raw y) ↔ x = y :=
    ⟨fun h => inj ((equal l (o x) (o y)).mpr h),by rintro rfl; exact reflexive G _⟩
  have hg : GroupDiagram.ReadsGroup G K raw p B
      (fun i => {x | OrdinaryGroups.read H (raw x) ∈ V i}) :=
    ⟨hp,hB,o,same,mul,fun i x => (test i).2 x,basis⟩
  exact ⟨p,B,L,r,rb,rl,hg,hd,recov G X D raw p B _ f d L hg hd⟩

end IU1796.ReverseGraphs
