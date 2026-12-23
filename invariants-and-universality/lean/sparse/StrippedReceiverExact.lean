module
public import DeletingArtificialLeavesExact
public import AllComponentMetricExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.OpenReceiver
open MenuNormalization PacketGraft CountablePackets AdjoinedLeaves
noncomputable section
variable {P : Palette.{u}} {κ m : Cardinal.{u}}

theorem packet_parent_leaf {b : Cardinal.{u}} (p : OpenMenu.Packet P κ m b)
    (h₂ : Cardinal.mk (p.sys.members p.first) = 2) {u v : p.points}
    (hu : p.sys.graph.Adj p.parent u) (hv : p.sys.graph.Adj p.parent v) : u = v := by
  obtain ⟨t,ht⟩ := iSup_adj.mp hu
  obtain ⟨w,hw⟩ := iSup_adj.mp hv
  have hT := (p.parentOnly t).mp (p.sys.supported ht).1
  have hW := (p.parentOnly w).mp (p.sys.supported hw).1
  subst t
  subst w
  let a : p.sys.members p.first := ⟨p.parent,(p.parentOnly p.first).mpr rfl⟩
  let x : p.sys.members p.first := ⟨u,(p.sys.supported ht).2⟩
  let y : p.sys.members p.first := ⟨v,(p.sys.supported hw).2⟩
  obtain ⟨z,hz,hAll⟩ := (Cardinal.mk_eq_two_iff' a).mp h₂
  have hx : x ≠ a := fun h => hu.ne ((congrArg Subtype.val h).symm)
  have hy : y ≠ a := fun h => hv.ne ((congrArg Subtype.val h).symm)
  exact congrArg Subtype.val ((hAll x hx).trans (hAll y hy).symm)

namespace Demand
variable (D : Demand P κ m)

def removed (x : D.graft.Points) : Prop := D.up x.1 = none ∧ x.2.val = (D.pkt x.1).parent

theorem no_children_at_parent (i : D.Index) (x : D.graft.Owned i) (hx : x.val = (D.pkt i).parent) :
    ∀ j, D.graft.up j ≠ some ⟨i,x⟩ := by
  intro j he
  cases h : D.up j with
  | none =>
    change D.graftUp j = some ⟨i,x⟩ at he
    rw [D.up_graph_of_none h] at he
    cases he
  | some w =>
    rcases w with ⟨k,w⟩
    change D.graftUp j = some ⟨i,x⟩ at he
    rw [D.up_graph_of_some h] at he
    have hp := congrArg (fun a : D.graft.Points => (⟨a.1,a.2.val⟩ : D.Point)) (Option.some.inj he)
    change (⟨k,w⟩ : D.Point) = ⟨i,x.val⟩ at hp
    have hB := D.tie (h.trans (congrArg some hp))
    rw [hx,(D.pkt i).parentLabel] at hB
    cases hB

theorem removed_leaves : LeafOutside (G:=D.graft.gluedSystem.graph) {x | ¬D.removed x} := by
  classical
  rintro ⟨i,x⟩ hi u v hu hv
  have hr : D.removed ⟨i,x⟩ := Decidable.not_not.mp hi
  have hS := D.graft.closed_owned_star x (D.no_children_at_parent i x hr.2)
  rw [← D.graft.point_owned x] at hu hv
  change u ∈ D.graft.gluedSystem.graph.neighborSet (D.graft.pointIn i x.val) at hu
  change v ∈ D.graft.gluedSystem.graph.neighborSet (D.graft.pointIn i x.val) at hv
  rw [← hS] at hu hv
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  exact congrArg (D.graft.pointIn i) (packet_parent_leaf (D.pkt i) (D.startBridge i hr.1)
    (hr.2 ▸ ha) (hr.2 ▸ hb))

theorem root_of_removed {x : D.graft.Points} (hx : D.removed x) :
    startOf D.graft x.1 = x.1 :=
  start_of_none D.graft (D.up_graph_of_none hx.1)

theorem removed_unique {x y : D.graft.Points} (hx : D.removed x) (hy : D.removed y) (h : x.1 = y.1) :
    x = y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  change i = j at h
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (hx.2.trans hy.2.symm))

end Demand

namespace Bank
variable (M : Bank P κ m)

def removed (x : M.frame.Points) : Prop := x.1.past = [] ∧ x.2.val = x.1.tip.Local.parent

theorem removed_leaf : LeafOutside (G:=M.frame.gluedSystem.graph) {x | ¬M.removed x} := by
  classical
  rintro ⟨i,x⟩ hi u v hu hv
  have hr : M.removed ⟨i,x⟩ := Decidable.not_not.mp hi
  have hLabel : i.tip.Local.exit x.val = none := hr.2.symm ▸ i.tip.Local.parentLabel
  have hS := M.frame.closed_owned_star x (M.no_child_off_exit i x hLabel)
  rw [← M.frame.point_owned x] at hu hv
  change u ∈ M.frame.gluedSystem.graph.neighborSet (M.frame.pointIn i x.val) at hu
  change v ∈ M.frame.gluedSystem.graph.neighborSet (M.frame.pointIn i x.val) at hv
  rw [← hS] at hu hv
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  have hA := i.valid
  change M.AcceptTail i.tip i.past at hA
  rw [hr.1] at hA
  exact congrArg (M.frame.pointIn i) (packet_parent_leaf i.tip.Local hA.2 (hr.2 ▸ ha) (hr.2 ▸ hb))

theorem root_of_removed {x : M.frame.Points} (hx : M.removed x) :
    startOf M.frame x.1 = x.1 := by
  apply start_of_none
  change M.up x.1 = none
  unfold Bank.up
  exact dite_eq_right (not_not_intro hx.1)

theorem removed_unique {x y : M.frame.Points} (hx : M.removed x) (hy : M.removed y) (h : x.1 = y.1) :
    x = y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  change i = j at h
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (hx.2.trans hy.2.symm))

end Bank


namespace Demand.Admission
variable {D : Demand P κ m} {M : Bank P κ m} (A : D.Admission M)

def embedding : D.graft.gluedSystem.graph ↪g M.frame.gluedSystem.graph where
  toFun := A.map.point
  inj' := A.map.point.injective
  map_rel_iff' := by
    intro x y
    change M.frame.gluedSystem.graph.Adj (A.map.point x) (A.map.point y) ↔ _
    rw [← edist_eq_one_iff_adj,← edist_eq_one_iff_adj,componentwise_metric A x y]

theorem removed_iff (x : D.graft.Points) : M.removed (A.embedding x) ↔ D.removed x := by
  rcases x with ⟨i,x⟩
  change ((A.addr i).past = [] ∧ (A.embed i).map.point x.val = (A.output i).val.parent)
    ↔ D.up i = none ∧ x.val = (D.pkt i).parent
  constructor
  · rintro ⟨h,hR⟩
    have hNone : D.up i = none := by
      cases hu : D.up i with
      | none => rfl
      | some w =>
        have hN := (A.addr_child i hu).1
        rw [h] at hN
        cases hN
    exact ⟨hNone,(A.embed i).map.point.injective (hR.trans (A.embed i).root.symm)⟩
  · rintro ⟨h,hx⟩
    exact ⟨A.addr_start i h,(congrArg (A.embed i).map.point hx).trans (A.embed i).root⟩

theorem up_start_none (i : D.Index) : D.up (startOf D.graft i) = none := by
  have h := start_none D.graft i
  cases he : D.up (startOf D.graft i) with
  | none => rfl
  | some x =>
    rcases x with ⟨j,x⟩
    change D.graftUp (startOf D.graft i) = none at h
    rw [D.up_graph_of_some he] at h
    cases h

def rootDummy (i : D.Index) : D.graft.Points :=
  let k := startOf D.graft i
  ⟨k,⟨(D.pkt k).parent,by
    change some (D.pkt k).parent ≠ D.port k
    have hh : D.up k = none := up_start_none (D:=D) i
    simp [Demand.port,hh]⟩⟩

theorem rootDummy_removed (i : D.Index) : D.removed (rootDummy (D:=D) i) :=
  ⟨up_start_none i,rfl⟩

theorem removed_neighbor (x : D.graft.Points) (y : M.frame.gluedSystem.graph.neighborSet (A.embedding x))
    (hy : M.removed y.val) : ∃ z : D.graft.gluedSystem.graph.neighborSet x,
      D.removed z.val ∧ A.embedding z.val = y.val := by
  have hA := reach_start M.frame y.property.reachable
  rw [M.root_of_removed hy] at hA
  change startOf M.frame (A.addr x.1) = y.val.1 at hA
  rw [actual_starts_of_addresses A] at hA
  let z := rootDummy (D:=D) x.1
  have hz : D.removed z := rootDummy_removed x.1
  have hz' : M.removed (A.embedding z) := (A.removed_iff z).mpr hz
  have he : A.embedding z = y.val := M.removed_unique hz' hy (show (A.embedding z).1 = y.val.1 from hA)
  have hZ : D.graft.gluedSystem.graph.Adj x z :=
    A.embedding.map_rel_iff.mp (he.symm ▸ y.property)
  exact ⟨⟨z,hZ⟩,hz,he⟩

def SourceCore : Set D.graft.Points := {x | ¬D.removed x}
def TargetCore : Set M.frame.Points := {x | ¬M.removed x}

def coreEmbedding :
    D.graft.gluedSystem.graph.induce (SourceCore (D:=D)) ↪g
      M.frame.gluedSystem.graph.induce (TargetCore (M:=M)) :=
  restrict (SourceCore (D:=D)) (TargetCore (M:=M)) A.embedding
    (fun x => (not_congr (A.removed_iff x.val)).mpr x.property)

theorem core_metric :
    PreservesEDist (D.graft.gluedSystem.graph.induce (SourceCore (D:=D)))
      (M.frame.gluedSystem.graph.induce (TargetCore (M:=M))) A.coreEmbedding :=
  restrict_metric _ _ A.embedding _ D.removed_leaves M.removed_leaf (componentwise_metric A)

theorem removed_fin (x : D.graft.Points) :
    Cardinal.mk (RemovedAt (G:=D.graft.gluedSystem.graph) (SourceCore (D:=D)) x) < ℵ₀ := by
  classical
  let U := RemovedAt (G:=D.graft.gluedSystem.graph) (SourceCore (D:=D)) x
  have hS : Subsingleton U := by
    constructor
    intro y z
    have hy : D.removed y.val.val := Decidable.not_not.mp y.property
    have hz : D.removed z.val.val := Decidable.not_not.mp z.property
    have hY := reach_start D.graft y.val.property.reachable
    have hZ := reach_start D.graft z.val.property.reachable
    rw [D.root_of_removed hy] at hY
    rw [D.root_of_removed hz] at hZ
    exact Subtype.ext (Subtype.ext (D.removed_unique hy hz (hY.symm.trans hZ)))
  let f : U → ULift.{u} Unit := fun _ => ⟨()⟩
  have hB := Cardinal.mk_le_of_injective (f:=f) (fun x y _ => Subsingleton.elim x y)
  exact hB.trans_lt (by simp)

def removedEquiv (x : D.graft.Points) :
    RemovedAt (G:=D.graft.gluedSystem.graph) (SourceCore (D:=D)) x ≃
      RemovedAt (G:=M.frame.gluedSystem.graph) (TargetCore (M:=M)) (A.embedding x) := by
  classical
  let f (z : RemovedAt (G:=D.graft.gluedSystem.graph) (SourceCore (D:=D)) x) :
      RemovedAt (G:=M.frame.gluedSystem.graph) (TargetCore (M:=M)) (A.embedding x) :=
    ⟨⟨A.embedding z.val.val,A.embedding.toHom.map_adj z.val.property⟩,
      fun h => z.property ((not_congr (A.removed_iff z.val.val)).mp h)⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => Subtype.ext (Subtype.ext (A.embedding.injective
    (congrArg (fun z => z.val.val) h))),?_⟩
  intro y
  obtain ⟨z,hz,he⟩ := A.removed_neighbor x y.val (Decidable.not_not.mp y.property)
  exact ⟨⟨z,fun h => h hz⟩,Subtype.ext (Subtype.ext he)⟩

theorem core_valency
    (h : ∀ x : SourceCore (D:=D), valency D.graft.gluedSystem.graph x.val =
      valency M.frame.gluedSystem.graph (A.embedding x.val)) :
    PreservesValency (D.graft.gluedSystem.graph.induce (SourceCore (D:=D)))
      (M.frame.gluedSystem.graph.induce (TargetCore (M:=M))) A.coreEmbedding :=
  restrict_degree _ _ A.embedding _ h (fun x => removed_fin x.val)
    (fun x => Cardinal.mk_congr (A.removedEquiv x.val))

theorem core_full (x : SourceCore (D:=D))
    (h : FillsStar D.graft.gluedSystem.graph M.frame.gluedSystem.graph A.embedding x.val) :
    FillsStar (D.graft.gluedSystem.graph.induce (SourceCore (D:=D)))
      (M.frame.gluedSystem.graph.induce (TargetCore (M:=M))) A.coreEmbedding x :=
  restrict_full _ _ A.embedding _ x h (fun z => (not_congr (A.removed_iff z)).mp)

end Demand.Admission
#print axioms Demand.Admission.core_metric
#print axioms Demand.Admission.core_valency
#print axioms Demand.Admission.core_full

#print axioms Demand.removed_leaves
#print axioms Bank.removed_leaf
end
end IU.Root.BlockIncidence.OpenReceiver
