module
public import CommonRootBankWitnessExact
public import LocalPacketHostMapExact
public import PacketRecutValencyExact
public import HostMenuReadoutExact
public import Ch17MenuTailUpperExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.MenuTheorem
open MenuNormalization MenuTail OpenReceiver OpenMenu CommonRootRouter HostMenuReadout
open CountablePackets IU.ValencyUpper
noncomputable section
variable {P : Palette.{u}} {κ m χ k : Cardinal.{u}} {W : Type u} (H : SimpleGraph W)

def rootProduct (hS : Shape H P m) (hD : ∀ x, valency H x < κ)
    (hI : ℵ₀ ≤ k) (hm : m < k) (hχ : χ ≤ k) (x : W) (hx : valency H x ≤ χ) :
    ProductAt P κ m k :=
  fun d => HostMenuReadout.menu H hS hD (hχ.trans d.property) (hm.trans_le d.property)
    (hI.trans d.property) x hx

theorem menuEmb_source_iso {V X : Type u} {G : SimpleGraph V} {K : SimpleGraph X}
    (f : G ≃g K) (h : MenuEmb K H m) : MenuEmb G H m := by
  obtain ⟨e,hI,hD,hF,hB⟩ := h
  let g := e.comp f.toEmbedding
  refine ⟨g,fun x y => (hI (f x) (f y)).trans (preservesEDist_of_iso f x y),
    fun x => (valency_iso f x).trans (hD (f x)),?_,?_⟩
  · intro x hx
    have hIm := Set.image_image (f:=fun y => f y) (g:=fun y => e y) (s:=G.neighborSet x)
    have hStar := PacketTheorem.iso_whole_star f x
    exact hIm.symm.trans ((congrArg (fun X => (fun y => e y) '' X) hStar).trans
      (hF (f x) ((valency_iso f x).symm.trans_le hx)))
  · intro L hL
    have hL' := hB (L.map f.toEmbedding) (PacketTheorem.iso_map_max f hL)
    have hEq : (L.map f.toEmbedding).map e.toEmbedding = L.map g.toEmbedding :=
      PacketTheorem.map_comp_eq L f.toEquiv.toEmbedding e.toEmbedding
    exact hEq ▸ hL'

variable (hS : Shape H P m) (hD : ∀ x, valency H x < κ)
variable (M : Bank P κ m) (d₀ : DegreeCode κ) (h₀ : M.cutoff ≤ d₀.value)
variable (C : Chart (κ:=κ) (k:=d₀.value) P m χ)

local notation "R" => augmented M d₀ h₀ C

theorem one_branch_in_readout (hχ : χ ≤ d₀.value)
    (f : (R).frame.gluedSystem.graph ↪g H)
    (hV : PreservesValency (R).frame.gluedSystem.graph H f)
    (hF : ∀ x, valency (R).frame.gluedSystem.graph x ≤ m →
      FillsStar (R).frame.gluedSystem.graph H f x)
    (hB : ∀ K, OrdinaryBlocks.IsMaximalBlock (R).frame.gluedSystem.graph K →
      OrdinaryBlocks.IsMaximalBlock H (K.map f.toEmbedding))
    (d : BridgePacket.Tail κ d₀.value) (p : M.MenuChoice d.val) :
    ∃ a ∈ (rootProduct H hS hD (M.infinite.trans h₀) (M.lower.trans_le h₀) hχ
        (f (centerGlobal M d₀ h₀ C))
        ((hV _).symm.trans_le (center_bound M d₀ h₀ C)) d).items, p.val ≤ a := by
  let z := branch M d₀ h₀ C d p
  let y := LocalHostPacket.atPoint (R) H f z p.val.parent
  have hy : y = f (markGlobal M d₀ h₀ C d) :=
    congrArg f (branch_parent M d₀ h₀ C d p)
  have hAdj : H.Adj (f (centerGlobal M d₀ h₀ C)) y :=
    hy.symm ▸ f.toHom.map_adj (center_adj_mark M d₀ h₀ C d)
  have hDeg : valency H y = d.val.value :=
    (congrArg (valency H) hy).trans ((hV _).symm.trans (mark_degree M d₀ h₀ C d))
  let u : Marker H (f (centerGlobal M d₀ h₀ C)) d.val.value := ⟨⟨y,hAdj⟩,hDeg⟩
  let e := LocalHostPacket.hostMap (R) H f z hB
  have ho := LocalHostPacket.hostMap_onto (R) H f z hB
  let b : Branch H y := ⟨e.tag p.val.first,e.mapMem ((p.val.parentOnly _).mpr rfl)⟩
  let B := HostMenuReadout.read H hS hD ((M.lower.trans_le h₀).trans_le d.property)
    ((M.infinite.trans h₀).trans d.property) hDeg b
  refine ⟨B,⟨⟨u,b⟩,rfl⟩,?_⟩
  exact ⟨OpenMenu.Packet.recut_of_valency p.val e ho (HostMenuReadout.conn H y)
    (HostMenuReadout.acyclic H y) (HostMenuReadout.laws H hS hD y)
    ((M.lower.trans_le h₀).trans_le d.property) ((M.infinite.trans h₀).trans d.property)
    (LocalHostPacket.host_point_degree (R) H f z hV)
    (LocalHostPacket.host_full (R) H f z hV hF)⟩

#print axioms one_branch_in_readout
end
end IU.Root.BlockIncidence.MenuTheorem
