module
public import AdjoinSourceBridgeExact
public import MappedCompletedPacketRecut

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.CompleteBody
open OpenMenu PacketGraft MenuGraft MenuNormalization IU.ValencyUpper OrdinaryBlocks CountablePackets
open AdjoinedLeaves
noncomputable section
variable {P : Palette.{u}} {κ m b : Cardinal.{u}} (A : Packet P κ m b)
local notation "F₀" => closedSystem A

theorem shape (h₂ : 2 ≤ m) (hB : ℵ₀ ≤ b) (hb : b < κ)
    (hC : ∀ t, Cardinal.mk (A.sys.members t) ≤ m) : Shape (F₀).graph P m := by
  intro K hK
  obtain ⟨t,rfl,_⟩ := (exact_blocks A K).mp hK
  exact (laws A h₂ hB hb hC).legal t

def augmentRoot : (complete A).Points := (embed A).point A.parent
abbrev augmentGraph := ArtificialSource.graph (F₀).graph (augmentRoot A)
abbrev rootedSystem := OrdinaryBlocks.system (augmentGraph A)
local notation "G₀" => augmentGraph A
local notation "U₀" => rootedSystem A

def rootedBridge :
    VariableSourcePacket.RootBridge (U₀) none (ArtificialSource.inc_conn (F₀).graph (augmentRoot A)
      (connected A)) :=
  ArtificialSource.bridge (F₀).graph (augmentRoot A) (connected A)

theorem rootedLaws (h₂ : 2 ≤ m) (hB : ℵ₀ ≤ b) (hb : b < κ)
    (hC : ∀ t, Cardinal.mk (A.sys.members t) ≤ m) :
    ConeCoding.Laws (U₀) P κ m :=
  ArtificialSource.laws (F₀).graph (augmentRoot A) (hB.trans hb.le) h₂
    (strict_cap A hB hb) (shape A h₂ hB hb hC)

theorem old_stars (x : (complete A).Points) (hx : x ≠ augmentRoot A) :
    FillsStar (F₀).graph (G₀) (ArtificialSource.old) x := by
  ext y
  cases y with
  | none =>
    constructor
    · rintro ⟨y,_,he⟩
      cases he
    · intro h
      exact (hx h).elim
  | some y =>
    constructor
    · rintro ⟨z,hz,he⟩
      exact (Option.some.inj he) ▸ hz
    · intro h
      exact ⟨y,h,rfl⟩

theorem old_valency (x : (complete A).Points) (hx : x ≠ augmentRoot A) :
    valency (G₀) (some x) = valency (F₀).graph x := by
  let e := ArtificialSource.oldIn (F₀).graph (augmentRoot A)
  let f := e.mapNeighborSet x
  have hF := old_stars A x hx
  apply (Cardinal.mk_congr (Equiv.ofBijective f ⟨f.injective,?_⟩)).symm
  rintro ⟨y,hy⟩
  obtain ⟨z,hz,he⟩ := hF.symm ▸ hy
  exact ⟨⟨z,hz⟩,Subtype.ext he⟩

theorem root_local_old_degree (hC : ∀ t, Cardinal.mk (A.sys.members t) ≤ m) :
    valency A.sys.graph A.parent ≤ m := by
  have hM : A.sys.graph.neighborSet A.parent ⊆ A.sys.members A.first := by
    intro x hx
    obtain ⟨t,ht⟩ := iSup_adj.mp hx
    have ht' := (A.parentOnly t).mp (A.sys.supported ht).1
    subst t
    exact (A.sys.supported ht).2
  exact (Cardinal.mk_le_mk_of_subset hM).trans (hC _)

theorem old_parent_low (hM : ℵ₀ ≤ m) (hB : ℵ₀ ≤ b) (hC : ∀ t, Cardinal.mk (A.sys.members t) ≤ m) :
    valency (G₀) (some (augmentRoot A)) ≤ m := by
  have hh := ArtificialSource.old_degree_le_plus_one (F₀).graph (augmentRoot A) (augmentRoot A)
  have he := degree_at_old A hB A.parent
  have he' : valency (F₀).graph (augmentRoot A) ≤ m := he.trans_le
    (by simpa only [Packet.wanted,A.parentLabel,Option.elim_none] using root_local_old_degree A hC)
  exact hh.trans ((add_le_add he' le_rfl).trans_eq (Cardinal.add_one_eq hM))

#print axioms rootedLaws
#print axioms old_parent_low
end
end IU.Root.BlockIncidence.WholeStar.CompleteBody
