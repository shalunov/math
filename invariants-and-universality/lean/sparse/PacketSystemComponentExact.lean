module
public import PacketRecutValencyExact
public import HostMenuReadoutExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.SystemComponent
open OpenMenu PacketCut PacketJoin MenuNormalization CountablePackets MenuCut OrdinaryBlocks
noncomputable section
variable {W J : Type u} (F : System W J) (r : W)
abbrev C := F.graph.connectedComponentMk r
abbrev Inside := (C F r).supp
abbrev LocalTag := {t : J // ∀ x ∈ F.members t, x ∈ Inside F r}

def system : System (Inside F r) (LocalTag F r) where
  members t := {x | x.val ∈ F.members t.val}
  piece t := (F.piece t.val).induce _
  supported h := F.supported h

variable (nF : ∀ t, Nonseparable (F.piece t))
variable (cF : ∀ t, F.members t = (F.piece t).support)

def localTag {t : J} {x : W} (hx : x ∈ Inside F r) (ht : x ∈ F.members t) : LocalTag F r :=
  ⟨t,fun _ hy => ConnectedComponent.eq.mpr
    (((nF t).connected (cF t ▸ hy) (cF t ▸ ht)).mono (F.piece_le t)) |>.trans hx⟩

include nF cF in
theorem graph_eq : (system F r).graph = (C F r).toSimpleGraph := by
  ext x y
  constructor
  · intro h
    obtain ⟨t,ht⟩ := iSup_adj.mp h
    exact F.piece_le t.val ht
  · intro h
    obtain ⟨t,ht⟩ := iSup_adj.mp (show F.graph.Adj x.val y.val from h)
    exact iSup_adj.mpr ⟨localTag F r nF cF x.property (F.supported ht).1,ht⟩

def membersEquiv (t : LocalTag F r) : F.members t.val ≃ (system F r).members t where
  toFun x := ⟨⟨x.val,t.property x.val x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

include nF cF in
theorem whole (t : LocalTag F r) : Nonseparable ((system F r).piece t) :=
  InternalSparse.SparseConnector.nonseparable_induce_of_support_subset
    (fun x hx => t.property x ((cF t.val).symm ▸ hx)) (nF t.val)

include cF in
theorem clears (t : LocalTag F r) : (system F r).members t = ((system F r).piece t).support := by
  ext x
  constructor
  · intro h
    have h' : x.val ∈ F.members t.val := h
    obtain ⟨y,hy⟩ := cF t.val ▸ h'
    exact ⟨⟨y,t.property y ((F.supported hy).2)⟩,hy⟩
  · rintro ⟨y,hy⟩
    exact (F.supported hy).1

def incl : (system F r).Map F where
  point := ⟨Subtype.val,Subtype.val_injective⟩
  tag := ⟨Subtype.val,Subtype.val_injective⟩
  mapMem := fun h => h
  mapEdge := fun h => h
  reflectEdge := fun _ _ h => h

theorem acyclic (hF : CycleFree F.incidence) : CycleFree (system F r).incidence :=
  fun _ p hp => hF (p.map (incl F r).incidenceHom) (hp.map (incl F r).incidenceHom_injective)

include nF cF in
theorem connected : (system F r).incidence.Preconnected :=
  WitnessDecoder.incidence_preconnected _ ((graph_eq F r nF cF).symm ▸ (C F r).connected_toSimpleGraph.preconnected)
    (fun t => by
      obtain ⟨x,y,h⟩ := (whole F r nF cF t).hasEdge
      exact ⟨x,(clears F r cF t).symm ▸ h.left_mem_support⟩)

include nF cF in
theorem degree (x : Inside F r) : valency (system F r).graph x = valency F.graph x.val := by
  rw [graph_eq F r nF cF]
  exact MenuGuestComponents.component_degree F.graph (C F r) x

variable {P : Palette.{u}} {κ m : Cardinal.{u}}
variable (L : ConeCoding.Laws F P κ m)

def blockIso (t : LocalTag F r) :
    (F.piece t.val).induce (F.piece t.val).support ≃g
      ((system F r).piece t).induce ((system F r).piece t).support where
  toEquiv :=
    { toFun := fun z => ⟨⟨z.val,t.property _ ((cF t.val).symm ▸ z.property)⟩,
        by
          rw [← clears F r cF t]
          change z.val ∈ F.members t.val
          rw [cF]
          exact z.property⟩
      invFun := fun z => ⟨z.val.val,by
        have h : z.val ∈ (system F r).members t := (clears F r cF t).symm ▸ z.property
        exact cF t.val ▸ (show z.val.val ∈ F.members t.val from h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

theorem piece_degree (t : LocalTag F r) (x : Inside F r) :
    valency ((system F r).piece t) x = valency (F.piece t.val) x.val := by
  let f (y : ((system F r).piece t).neighborSet x) : (F.piece t.val).neighborSet x.val := ⟨y.val.val,y.property⟩
  exact Cardinal.mk_congr (Equiv.ofBijective f ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun y : (F.piece t.val).neighborSet x.val => y.val) h)),
    fun y => ⟨⟨⟨y.val,t.property _ (F.supported y.property).2⟩,y.property⟩, rfl⟩⟩)

include L nF cF in
theorem laws : ConeCoding.Laws (system F r) P κ m where
  whole := whole F r nF cF
  clears := clears F r cF
  valency_lt := fun x => (degree F r nF cF x).trans_lt (L.valency_lt x.val)
  legal := by
    intro t
    have h := L.legal t.val
    have he := Cardinal.mk_congr (blockIso F r cF t).toEquiv
    refine ⟨(P.invariant (blockIso F r cF t)).mp h.1,fun hm => he.symm.trans_le (h.2.1 hm),?_⟩
    intro x hx
    rw [piece_degree,degree F r nF cF]
    have hy : x ∈ (system F r).members t := (clears F r cF t).symm ▸ hx
    have hy' : x.val ∈ F.members t.val := hy
    have hl := h.2.2 x.val (cF t.val ▸ hy')
    exact ⟨he.symm.trans_le hl.1,hl.2⟩

#print axioms graph_eq
#print axioms laws
end
end IU.Root.BlockIncidence.WholeStar.SystemComponent
