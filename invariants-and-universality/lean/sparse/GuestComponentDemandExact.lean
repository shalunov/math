module
public import AdjoinSourceBridgeExact
public import ComponentDemandSumExact
public import SourceCapacitiesExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.MenuGuestComponents
open OrdinaryBlocks MenuNormalization MenuCut VariableSourcePacket OpenReceiver
open InternalSparse.SparseConnector IU.ValencyUpper
noncomputable section
variable {V : Type u} (G : SimpleGraph V)

theorem component_degree (i : G.ConnectedComponent) (x : i.supp) :
    valency i.toSimpleGraph x = valency G x.val := by
  let f : i.toSimpleGraph.neighborSet x → G.neighborSet x.val :=
    fun y => ⟨y.val.val,y.property⟩
  refine Cardinal.mk_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro y z h
    exact Subtype.ext (Subtype.ext (congrArg (fun u : G.neighborSet x.val => u.val) h))
  · rintro ⟨y,hy⟩
    exact ⟨⟨⟨y,i.mem_supp_of_adj_mem_supp x.property hy⟩,hy⟩,rfl⟩

theorem component_shape {P : Palette.{u}} {m : Cardinal.{u}} (hS : Shape G P m)
    (i : G.ConnectedComponent) : Shape i.toSimpleGraph P m := by
  intro K hK
  let e : i.supp ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let L := K.map e
  have hL : IsMaximalBlock G L := by
    have hLG : L ≤ G := by
      intro x y h
      obtain ⟨x,y,hh,rfl,rfl⟩ := (map_adj e _ _ _).mp h
      exact hK.1 hh
    have hLN := InternalSparse.SplitCompletion.nonseparable_map e hK.2.1
    refine ⟨hLG,hLN,?_⟩
    intro F hFG hLF hFN
    obtain ⟨x,y,hxy⟩ := hK.2.1.hasEdge
    have hImg : L.Adj x.val y.val := (map_adj e _ _ _).mpr ⟨x,y,hxy,rfl,rfl⟩
    have hC : F.support ⊆ i.supp := by
      intro z hz
      have hReach : G.Reachable x.val z := (hFN.connected (hLF hImg).left_mem_support hz).mono hFG
      exact (i.mem_supp_iff z).mpr ((ConnectedComponent.eq.mpr hReach).symm.trans x.property)
    have hLocal : F.induce i.supp ≤ K := hK.2.2 _
      (by intro x y h; exact hFG h)
      (by intro x y h; exact hLF ((map_adj e _ _ _).mpr ⟨x,y,h,rfl,rfl⟩))
      (nonseparable_induce_of_support_subset hC hFN)
    intro x y h
    exact (map_adj e _ _ _).mpr ⟨⟨x,hC h.left_mem_support⟩,⟨y,hC h.right_mem_support⟩,hLocal h,rfl,rfl⟩
  have hF := hS _ hL
  have hI := OpenReceiver.Bank.supportRename K e
  have hSize : Cardinal.mk K.support = Cardinal.mk L.support := Cardinal.mk_congr hI.toEquiv
  refine ⟨(P.invariant hI).mpr hF.1,fun h => hSize.trans_le (hF.2.1 h),?_⟩
  intro x hx
  have hSup : x.val ∈ L.support := by
    obtain ⟨y,hy⟩ := hx
    exact ⟨y.val,(map_adj e _ _ _).mpr ⟨x,y,hy,rfl,rfl⟩⟩
  have hv : valency K x = valency L x.val := Cardinal.mk_congr (OpenReceiver.Bank.neighborRename K e x)
  rw [hSize,hv,component_degree G i x]
  exact hF.2.2 x.val hSup

variable {κ m : Cardinal.{u}} {P : Palette.{u}} (hκ : κ.IsSingular) (h2 : 2 ≤ m)
variable (hS : Shape G P m) (hD : ∀ x, valency G x < κ) (hSize : Cardinal.mk V ≤ κ)
variable (k : Cardinal.{u}) (hk : k < κ) (hkI : ℵ₀ ≤ k) (hmk : m < k)

abbrev Comp := G.ConnectedComponent
def ordinalIndex : Comp G ↪ κ.ord.ToType :=
  ((Cardinal.le_def _ _).mp (((ForestHost.component_size G).trans hSize).trans_eq (Cardinal.mk_ord_toType κ).symm)).some
def start (i : Comp G) := ScaleDemandPool.startScale hκ k hk (ordinalIndex G hSize) i
def root (i : Comp G) : i.supp := Classical.choice i.connected_toSimpleGraph.nonempty
abbrev extended (i : Comp G) := ArtificialSource.sys i.toSimpleGraph (root G i)
abbrev extendedConn (i : Comp G) :=
  ArtificialSource.inc_conn i.toSimpleGraph (root G i) i.connected_toSimpleGraph.preconnected
abbrev extendedFree (i : Comp G) := incidence_cycleFree (ArtificialSource.graph i.toSimpleGraph (root G i))
abbrev extendedBridge (i : Comp G) :=
  ArtificialSource.bridge i.toSimpleGraph (root G i) i.connected_toSimpleGraph.preconnected
include hκ h2 hS hD in
theorem extendedLaws (i : Comp G) : ConeCoding.Laws (extended G i) P κ m :=
  ArtificialSource.laws i.toSimpleGraph (root G i) hκ.aleph0_le h2
    (fun x => (component_degree G i x).trans_lt (hD x.val)) (component_shape G hS i)
include hκ hSize hk in
theorem start_up (i : Comp G) : k < start G hκ hSize k hk i :=
  ScaleDemandPool.startScale_above hκ k hk (ordinalIndex G hSize) i
include hκ hSize hk in
theorem start_lt (i : Comp G) : start G hκ hSize k hk i < κ :=
  ScaleDemandPool.startScale_lt hκ k hk (ordinalIndex G hSize) i

def componentDemand (i : Comp G) : Demand P κ m :=
  demand (extended G i) none (extendedConn G i) (start G hκ hSize k hk i)
    (extendedFree G i) (extendedBridge G i) (extendedLaws G hκ h2 hS hD i)
    (hmk.trans (start_up G hκ hSize k hk i))
    (hkI.trans (start_up G hκ hSize k hk i).le)
    (start_lt G hκ hSize k hk i)

#print axioms componentDemand
end
end IU.Root.BlockIncidence.MenuGuestComponents
