module
public import GuestComponentDemandExact
public import ComponentSumGraphIsoExact
public import ExactSourceDummy
public import DefaultBridgeBankExact
public import StrippedOntoBlocksExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.MenuGuestComponents
open OrdinaryBlocks MenuNormalization MenuTail MenuCut VariableSourcePacket OpenReceiver
open CountablePackets AdjoinedLeaves IU.ValencyUpper ActualVariableCut OpenMenu
noncomputable section
variable {V : Type u} (G : SimpleGraph V)
variable {κ m : Cardinal.{u}} {P : Palette.{u}} (hκ : κ.IsSingular) (h2 : 2 ≤ m)
variable (hS : Shape G P m) (hD : ∀ x, valency G x < κ) (hSize : Cardinal.mk V ≤ κ)
variable (k : Cardinal.{u}) (hk : k < κ) (hkI : ℵ₀ ≤ k) (hmk : m < k)

local notation "D" => componentDemand G hκ h2 hS hD hSize k hk hkI hmk
local notation "E" => Demand.sum D
local notation "b₀" => start G hκ hSize k hk
local notation "SS" => extended G
local notation "Conn" => extendedConn G
local notation "Fre" => extendedFree G
local notation "Br" => extendedBridge G
local notation "L" => extendedLaws G hκ h2 hS hD

include hκ hSize hk hmk in
theorem bAbove (i : Comp G) : m < b₀ i := hmk.trans (start_up G hκ hSize k hk i)
include hκ hSize hk hkI in
theorem bInf (i : Comp G) : ℵ₀ ≤ b₀ i := hkI.trans (start_up G hκ hSize k hk i).le
local notation "mb" => bAbove G hκ hSize k hk hmk
local notation "ib" => bInf G hκ hSize k hk hkI
local notation "lb" => start_lt G hκ hSize k hk

def compDemandIso (i : Comp G) :
    ArtificialSource.graph i.toSimpleGraph (root G i) ≃g (D i).graft.gluedSystem.graph := by
  let f := exactSource (SS i) none (Conn i) (b₀ i) (Fre i) (Br i) (L i) (mb i) (ib i) (lb i)
  refine { toEquiv := f.toEquiv, map_rel_iff' := ?_ }
  intro x y
  exact f.map_rel_iff.trans (iff_of_eq (congrArg (fun A : SimpleGraph (Option i.supp) => A.Adj x y)
    (system_graph (ArtificialSource.graph i.toSimpleGraph (root G i)))))

theorem comp_removed (i : Comp G) (x : Option i.supp) :
    (D i).removed (compDemandIso G hκ h2 hS hD hSize k hk hkI hmk i x) ↔ x = none := by
  have h := source_removed_iff (SS i) none (Conn i) (b₀ i) (Fre i) (Br i) (L i)
    (mb i) (ib i) (lb i) x
  exact h

def sigmaIso {J : Type u} {X Y : J → Type u} {A : ∀ i, SimpleGraph (X i)}
    {B : ∀ i, SimpleGraph (Y i)} (e : ∀ i, A i ≃g B i) :
    sigmaGraph A ≃g sigmaGraph B where
  toEquiv := Equiv.sigmaCongrRight fun i => (e i).toEquiv
  map_rel_iff' := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    constructor
    · rintro ⟨h,ha⟩
      change i = j at h
      subst j
      exact ⟨rfl,(e i).map_rel_iff.mp ha⟩
    · rintro ⟨h,ha⟩
      change i = j at h
      subst j
      exact ⟨rfl,(e i).toHom.map_adj ha⟩

def extendedIso :
    sigmaGraph (fun i : Comp G => ArtificialSource.graph i.toSimpleGraph (root G i)) ≃g
      (E).graft.gluedSystem.graph :=
  (sigmaIso (compDemandIso G hκ h2 hS hD hSize k hk hkI hmk)).trans (Demand.sumGraphIso D)

theorem sum_removed_iff (a : Σ i : Comp G, Option i.supp) :
    (E).removed (extendedIso G hκ h2 hS hD hSize k hk hkI hmk a) ↔ a.2 = none :=
  (Demand.sum_removed D a.1 _).trans (comp_removed G hκ h2 hS hD hSize k hk hkI hmk a.1 a.2)

local notation "ex" => extendedIso G hκ h2 hS hD hSize k hk hkI hmk
abbrev coreSet : Set (E).graft.Points := {x | ¬(E).removed x}
local notation "keep" => coreSet G hκ h2 hS hD hSize k hk hkI hmk

def originalCoreIso : G ≃g ((E).graft.gluedSystem.graph.induce keep) := by
  let f := ForestHost.componentIso G
  let step (a : Σ i : Comp G, i.supp) : Σ i : Comp G, Option i.supp := ⟨a.1,some a.2⟩
  let F (x : V) : keep := ⟨ex (step (f x)),fun h =>
    Option.some_ne_none _ ((sum_removed_iff G hκ h2 hS hD hSize k hk hkI hmk (step (f x))).mp h)⟩
  have hInject : Function.Injective step := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have he : i = j := congrArg Sigma.fst h
    subst j
    exact congrArg (Sigma.mk i) (Option.some.inj (eq_of_heq (Sigma.mk.inj h).2))
  refine { toEquiv := Equiv.ofBijective F ⟨fun _ _ h => f.injective
      (hInject ((ex).injective (congrArg Subtype.val h))),?_⟩, map_rel_iff' := ?_ }
  · rintro ⟨y,hy⟩
    obtain ⟨⟨i,x⟩,rfl⟩ := (ex).surjective y
    cases x with
    | none => exact (hy ((sum_removed_iff G hκ h2 hS hD hSize k hk hkI hmk ⟨i,none⟩).mpr rfl)).elim
    | some z =>
      obtain ⟨w,hw⟩ := f.surjective ⟨i,z⟩
      exact ⟨w,Subtype.ext (congrArg ex (congrArg step hw))⟩
  · intro x y
    change (E).graft.gluedSystem.graph.Adj (ex (step (f x))) (ex (step (f y))) ↔ G.Adj x y
    rw [(ex).map_rel_iff,← f.map_rel_iff]
    generalize f x = a
    generalize f y = b
    rcases a with ⟨i,x⟩
    rcases b with ⟨j,y⟩
    constructor
    · rintro ⟨h,ha⟩
      change i = j at h
      subst j
      exact ⟨rfl,ha⟩
    · rintro ⟨h,ha⟩
      change i = j at h
      subst j
      exact ⟨rfl,ha⟩

theorem total_wanted (x : keep) :
    valency (E).graft.gluedSystem.graph x.val = ((E).pkt x.val.1).wanted x.val.2.val := by
  obtain ⟨⟨i,y⟩,h⟩ := (Demand.sumGraphIso D).surjective x.val
  have hV := valency_iso (Demand.sumGraphIso D) ⟨i,y⟩
  have he : x.val = Demand.liftGlobal D i y := h.symm
  have hp : ¬(D i).removed y := fun H => x.property (he ▸ (Demand.sum_removed D i y).mpr H)
  have hD' := actual_graft_degree (SS i) none (Conn i) (b₀ i) (Fre i) (Br i) (L i)
    (mb i) (ib i) (lb i) y hp
  change _ = ((E).pkt x.val.1).wanted x.val.2.val
  rw [he]
  exact hV.symm.trans ((sigmaGraphIn_valency (fun i => (D i).graft.gluedSystem.graph) i y).symm.trans hD')

theorem whole_child (i : (E).Index) (x : (E).X i) (d : DegreeCode κ)
    (h : ((E).pkt i).exit x = some d) : Cardinal.mk ((E).Children ⟨i,x⟩) ≤ d.value :=
  Demand.sum_child_le D (fun i => ScaleDemandPool.SourceRoot.child_card_le (SS i) none
    (Conn i) (b₀ i) (Fre i) (Br i) (L i) (mb i) (ib i) (lb i)) i x d h

theorem initial_budget (b : Cardinal.{u}) :
    Cardinal.mk {i : (E).StartsSet // ((E).scale i.val).value ≤ b} ≤ b :=
  Demand.sum_start_le D b₀ b (ScaleDemandPool.startScale_budget hκ k hk (ordinalIndex G hSize) b)
    (fun i => coded_start_value (SS i) none (Conn i) (b₀ i) (Fre i) (Br i) (L i) (mb i) (ib i) (lb i))
    (fun i => coded_start_unique (SS i) none (Conn i) (b₀ i) (Fre i) (Br i) (L i) (mb i) (ib i) (lb i))

theorem levels_above (i : (E).Index) : k ≤ ((E).scale i).value := by
  rcases i with ⟨i,j⟩
  have hh := scale_lt_ambient (SS i) none (Conn i) (b₀ i) (lb i) (Fre i) (L i).valency_lt j.val
  have hv : ((E).scale ⟨i,j⟩).value =
      (cutCell (SS i) none (Conn i) (b₀ i) j.val).scale := DegreeCode.value_encode κ _ hh
  rw [hv]
  exact (start_up G hκ hSize k hk i).le.trans
    (ActualVariableCut.scale_ge_start (SS i) none (Conn i) (b₀ i) j.val)

theorem whole_levels (d : DegreeCode κ) : Cardinal.mk ((E).AtLevel d) ≤ d.value := by
  by_cases hd : k ≤ d.value
  · exact (E).exact_budget (whole_child G hκ h2 hS hD hSize k hk hkI hmk) d
      (hkI.trans hd) (initial_budget G hκ h2 hS hD hSize k hk hkI hmk d.value)
  · have : IsEmpty ((E).AtLevel d) :=
      ⟨fun i => hd (i.property ▸ levels_above G hκ h2 hS hD hSize k hk hkI hmk i.val)⟩
    simp


def guestRequest :
    ∀ d : BridgePacket.Tail κ k, Menu (Packet P κ m d.val.value) d.val.value :=
  fun d => (E).request d.val (whole_levels G hκ h2 hS hD hSize k hk hkI hmk d.val)

def guestAdmission (a : ∀ d : BridgePacket.Tail κ k, Menu (Packet P κ m d.val.value) d.val.value)
    (h : guestRequest G hκ h2 hS hD hSize k hk hkI hmk ≤ a) :
    (E).Admission (BridgePacket.fromMenuProduct h2 hmk hkI hk a) := by
  let M := BridgePacket.fromMenuProduct h2 hmk hkI hk a
  apply (E).bankAdmission M (whole_levels G hκ h2 hS hD hSize k hk hkI hmk)
    (whole_child G hκ h2 hS hD hSize k hk hkI hmk)
  intro d x hx
  by_cases hd : k ≤ d.value
  · obtain ⟨y,hy,hxy⟩ := h ⟨d,hd⟩ x hx
    exact ⟨y,BridgePacket.menu_in_bank h2 hmk hkI hk a ⟨d,hd⟩ hy,hxy⟩
  · obtain ⟨i,hi⟩ := hx
    exact (hd (i.property ▸ levels_above G hκ h2 hS hD hSize k hk hkI hmk i.val)).elim

theorem actual_upper_embedding
    (a : ∀ d : BridgePacket.Tail κ k, Menu (Packet P κ m d.val.value) d.val.value)
    (h : guestRequest G hκ h2 hS hD hSize k hk hkI hmk ≤ a) :
    MenuEmb G ((BridgePacket.fromMenuProduct h2 hmk hkI hk a).frame.gluedSystem.graph.induce
      (Demand.Admission.TargetCore (M:=BridgePacket.fromMenuProduct h2 hmk hkI hk a))) m := by
  let A := guestAdmission G hκ h2 hS hD hSize k hk hkI hmk a h
  let f := originalCoreIso G hκ h2 hS hD hSize k hk hkI hmk
  let e := A.coreEmbedding.comp f.toEmbedding
  have hV (x : keep) := total_wanted G hκ h2 hS hD hSize k hk hkI hmk x
  have hNP (x : keep) : x.val.2.val ≠ ((E).pkt x.val.1).parent := by
    intro hh
    cases hu : (E).up x.val.1 with
    | none => exact x.property ⟨hu,hh⟩
    | some y =>
      have hR := x.val.2.property
      apply hR
      change some x.val.2.val = (E).port x.val.1
      rw [Demand.port,hu]
      exact congrArg some hh
  have hD' := A.core_valency (fun x => A.exact_owned_degree x.val (hNP x) (hV x))
  refine ⟨e,fun x y => (A.core_metric (f x) (f y)).trans (preservesEDist_of_iso f x y),
    fun x => (valency_iso f x).trans (hD' (f x)),?_,?_⟩
  · intro x hx
    change (fun y => A.coreEmbedding (f y)) '' G.neighborSet x = _
    have hI := Set.image_image (f:=fun y => f y) (g:=fun y => A.coreEmbedding y) (s:=G.neighborSet x)
    have hStar := PacketTheorem.iso_whole_star f x
    exact hI.symm.trans ((congrArg (fun X => (fun y => A.coreEmbedding y) '' X) hStar).trans
      (A.core_exact_protected hV hNP (f x) ((valency_iso f x).symm.trans_le hx)))
  · intro K hK
    have hB' := A.core_onto_blocks (K.map f.toEmbedding) (PacketTheorem.iso_map_max f hK)
    have hMap : (K.map f.toEmbedding).map A.coreEmbedding.toEmbedding = K.map e.toEmbedding :=
      PacketTheorem.map_comp_eq K f.toEquiv.toEmbedding A.coreEmbedding.toEmbedding
    exact hMap ▸ hB'

#print axioms actual_upper_embedding

#print axioms originalCoreIso
#print axioms total_wanted
#print axioms whole_levels

end
end IU.Root.BlockIncidence.MenuGuestComponents
