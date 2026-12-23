module
public import CodedPacketForestExact
public import SingularSparseConnector
public import PacketReadbackExact

@[expose] public section
open scoped Cardinal
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.PacketSemantic
open PacketDictionary
noncomputable section

/-- The host tests exactly the structure of a countable packet, not its
unknown source guest. The external port is part of one initial block. -/
structure Presentation (P : Packet) where
  X : Type u
  B : Type u
  S : System X B
  point : X ↪ ℕ
  tag : B ↪ ℕ
  port : Option X
  root : X
  exits : Set (ℕ × X)
  name_eq : namePacket S point tag port exits = P
  conn : S.incidence.Preconnected
  free : CycleFree S.incidence
  nonsep : ∀ b, OrdinaryBlocks.Nonseparable (S.piece b)
  root_port : port = some root ∨ port = none
  port_block : ∀ x, port = some x → ∃! b, x ∈ S.members b
  exits_at : ∀ n, ∀ {x y}, (n,x) ∈ exits → (n,y) ∈ exits → x = y
  exits_unique : ∀ x, ∀ {m n}, (m,x) ∈ exits → (n,x) ∈ exits → m = n
  exits_owned : ∀ n x, (n,x) ∈ exits → some x ≠ port

def admissible (P : Packet) : Prop := Nonempty (Presentation.{u} P)

variable {P Q : Packet}

theorem pt_countable (a : Presentation.{u} P) : Cardinal.mk a.X ≤ ℵ₀ := by
  exact (Cardinal.mk_le_of_injective (f := fun x => (ULift.up (a.point x) : ULift.{u} ℕ))
    (ULift.up_injective.comp a.point.injective)).trans_eq (by simp)

theorem block_countable (a : Presentation.{u} P) : Cardinal.mk a.B ≤ ℵ₀ := by
  exact (Cardinal.mk_le_of_injective (f := fun x => (ULift.up (a.tag x) : ULift.{u} ℕ))
    (ULift.up_injective.comp a.tag.injective)).trans_eq (by simp)

def sameRange {s t : Set ℕ} (e : s = t) : s ≃ t :=
  ⟨fun x => ⟨x.val,e ▸ x.property⟩,fun x => ⟨x.val,e.symm ▸ x.property⟩,fun _ => rfl,fun _ => rfl⟩

def pointEquiv (a b : Presentation.{u} P) : a.X ≃ b.X :=
  let e : Set.range a.point = Set.range b.point := by
    have ha := congrArg Packet.points a.name_eq
    have hb := congrArg Packet.points b.name_eq
    exact ha.trans hb.symm
  (Equiv.ofInjective a.point a.point.injective).trans
    ((sameRange e).trans (Equiv.ofInjective b.point b.point.injective).symm)

theorem pointEquiv_name (a b : Presentation.{u} P) (x : a.X) :
    b.point (pointEquiv a b x) = a.point x := by
  unfold pointEquiv
  exact congrArg Subtype.val (Equiv.apply_symm_apply (Equiv.ofInjective b.point b.point.injective) _)

def tagEquiv (a b : Presentation.{u} P) : a.B ≃ b.B :=
  let e : Set.range a.tag = Set.range b.tag := by
    have ha := congrArg Packet.blocks a.name_eq
    have hb := congrArg Packet.blocks b.name_eq
    exact ha.trans hb.symm
  (Equiv.ofInjective a.tag a.tag.injective).trans
    ((sameRange e).trans (Equiv.ofInjective b.tag b.tag.injective).symm)

theorem tagEquiv_name (a b : Presentation.{u} P) (x : a.B) :
    b.tag (tagEquiv a b x) = a.tag x := by
  unfold tagEquiv
  exact congrArg Subtype.val (Equiv.apply_symm_apply (Equiv.ofInjective b.tag b.tag.injective) _)

theorem actual_incidence_matches (a b : Presentation.{u} P) (i : a.B) (x : a.X) :
    pointEquiv a b x ∈ b.S.members (tagEquiv a b i) ↔ x ∈ a.S.members i := by
  rw [← named_incidence b.S b.point b.tag b.port b.exits, b.name_eq]
  rw [← named_incidence a.S a.point a.tag a.port a.exits, a.name_eq]
  rw [tagEquiv_name,pointEquiv_name]

theorem actual_adjacency_matches (a b : Presentation.{u} P) (i : a.B) (x y : a.X) :
    (b.S.piece (tagEquiv a b i)).Adj (pointEquiv a b x) (pointEquiv a b y) ↔
      (a.S.piece i).Adj x y := by
  rw [← named_adjacency b.S b.point b.tag b.port b.exits, b.name_eq]
  rw [← named_adjacency a.S a.point a.tag a.port a.exits, a.name_eq]
  rw [tagEquiv_name,pointEquiv_name,pointEquiv_name]

theorem actual_port_matches (a b : Presentation.{u} P) :
    a.port.map (pointEquiv a b) = b.port := by
  apply Option.ext
  intro y
  obtain ⟨x,rfl⟩ := (pointEquiv a b).surjective y
  constructor
  · intro h
    have h1 : a.port = some x := Option.map_injective (pointEquiv a b).injective h
    apply (named_incoming b.S b.point b.tag b.port b.exits _).mp
    rw [b.name_eq,pointEquiv_name]
    have hh := (named_incoming a.S a.point a.tag a.port a.exits _).mpr h1
    rw [a.name_eq] at hh
    exact hh
  · intro h
    change Option.map (pointEquiv a b) a.port = Option.map (pointEquiv a b) (some x)
    apply congrArg (Option.map (pointEquiv a b))
    apply (named_incoming a.S a.point a.tag a.port a.exits _).mp
    rw [a.name_eq,← pointEquiv_name a b x]
    have hh := (named_incoming b.S b.point b.tag b.port b.exits _).mpr h
    rw [b.name_eq] at hh
    exact hh

theorem actual_exit_matches (a b : Presentation.{u} P) (n : ℕ) (x : a.X) :
    (n,pointEquiv a b x) ∈ b.exits ↔ (n,x) ∈ a.exits := by
  rw [← named_exit b.S b.point b.tag b.port b.exits, b.name_eq]
  rw [← named_exit a.S a.point a.tag a.port a.exits, a.name_eq]
  rw [pointEquiv_name]

theorem actual_exit_available (a : Presentation.{u} P) (n : ℕ)
    (h : ∃ j, (n,j) ∈ P.numberedExit) : ∃ x, (n,x) ∈ a.exits := by
  rw [← a.name_eq] at h
  obtain ⟨_,x,_,hx⟩ := h
  exact ⟨x,hx⟩

theorem actual_incoming_flag (a : Presentation.{u} P) : a.port.isSome = P.incoming.isSome := by
  have he := congrArg (fun p : Packet => p.incoming.isSome) a.name_eq
  change (a.port.map a.point).isSome = P.incoming.isSome at he
  refine Eq.trans ?_ he
  cases a.port <;> rfl

#print axioms pt_countable
#print axioms block_countable
#print axioms actual_incidence_matches
#print axioms actual_adjacency_matches
#print axioms actual_port_matches
#print axioms actual_exit_matches

end
end IU.Root.BlockIncidence.PacketSemantic
