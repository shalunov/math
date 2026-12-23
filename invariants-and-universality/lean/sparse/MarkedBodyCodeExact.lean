module
public import BoundedBodyCapacityExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.Body
open OpenMenu MenuNormalization CountablePackets PacketCut PacketJoin MenuCut MenuTheorem IU.ValencyUpper
noncomputable section
variable {P : Palette.{u}} {κ m b θ : Cardinal.{u}}

structure Diagram (D L : Type u) where
  points : Set D
  tags : Set D
  edge : Set (D × D × D)
  mark : Set (D × L)
  center : D

structure Naming (A : Packet P κ m b) (D : Type u) where
  point : A.points ↪ D
  tag : A.tags ↪ D

variable {D : Type u} {A B : Packet P κ m b} (N : Naming A D)

def diagram : Diagram D (InfLevel κ) where
  points := Set.range N.point
  tags := Set.range N.tag
  edge := {p | ∃ (t : A.tags) (x y : A.points),
    (A.sys.piece t).Adj x y ∧ (N.tag t,N.point x,N.point y) = p}
  mark := {p | ∃ x : A.points, A.exit x = some p.2.val ∧ N.point x = p.1}
  center := N.point A.parent

def sameSet {s t : Set D} (h : s = t) : s ≃ t :=
  ⟨fun x => ⟨x.val,h ▸ x.property⟩,fun y => ⟨y.val,h.symm ▸ y.property⟩,fun _ => rfl,fun _ => rfl⟩

def sameRangeEquiv {X Y : Type u} (f : X ↪ D) (g : Y ↪ D) (h : Set.range f = Set.range g) : X ≃ Y :=
  ((Equiv.ofInjective f f.injective).trans (sameSet h)).trans (Equiv.ofInjective g g.injective).symm

theorem sameRangeEquiv_spec {X Y : Type u} (f : X ↪ D) (g : Y ↪ D) (h : Set.range f = Set.range g)
    (x : X) : g (sameRangeEquiv f g h x) = f x := by
  let E := Equiv.ofInjective g g.injective
  let p := (sameSet h) (Equiv.ofInjective f f.injective x)
  exact congrArg Subtype.val (E.apply_symm_apply p)

variable (M : Naming B D) (h : diagram N = diagram M)

def pointEq : A.points ≃ B.points :=
  sameRangeEquiv N.point M.point (congrArg Diagram.points h)
def tagEq : A.tags ≃ B.tags :=
  sameRangeEquiv N.tag M.tag (congrArg Diagram.tags h)

theorem pointEq_code (x : A.points) : M.point (pointEq N M h x) = N.point x :=
  sameRangeEquiv_spec _ _ _ _
theorem tagEq_code (t : A.tags) : M.tag (tagEq N M h t) = N.tag t :=
  sameRangeEquiv_spec _ _ _ _

theorem edge_iff {t : A.tags} {x y : A.points} :
    (B.sys.piece (tagEq N M h t)).Adj (pointEq N M h x) (pointEq N M h y) ↔
      (A.sys.piece t).Adj x y := by
  have he := congrArg Diagram.edge h
  constructor
  · intro h₀
    have hh : (N.tag t,N.point x,N.point y) ∈ (diagram M).edge :=
      ⟨tagEq N M h t,pointEq N M h x,pointEq N M h y,h₀,
        by rw [tagEq_code,pointEq_code,pointEq_code]⟩
    rw [← he] at hh
    obtain ⟨s,u,v,hB,hh⟩ := hh
    have he₁ : s = t := N.tag.injective (congrArg Prod.fst hh)
    have he₂ : u = x := N.point.injective (congrArg (fun p => p.2.1) hh)
    have he₃ : v = y := N.point.injective (congrArg (fun p => p.2.2) hh)
    exact he₁ ▸ he₂ ▸ he₃ ▸ hB
  · intro h₀
    have hh : (N.tag t,N.point x,N.point y) ∈ (diagram N).edge := ⟨t,x,y,h₀,rfl⟩
    rw [he] at hh
    obtain ⟨s,u,v,hB,hh⟩ := hh
    have ht := M.tag.injective ((congrArg Prod.fst hh).trans (tagEq_code N M h t).symm)
    have hx := M.point.injective ((congrArg (fun p => p.2.1) hh).trans (pointEq_code N M h x).symm)
    have hy := M.point.injective ((congrArg (fun p => p.2.2) hh).trans (pointEq_code N M h y).symm)
    exact ht ▸ hx ▸ hy ▸ hB

theorem incidence_iff {t : A.tags} {x : A.points} :
    pointEq N M h x ∈ B.sys.members (tagEq N M h t) ↔ x ∈ A.sys.members t := by
  rw [A.clears,B.clears]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨y,rfl⟩ := (pointEq N M h).surjective y
    exact ⟨y,(edge_iff N M h).mp hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨pointEq N M h y,(edge_iff N M h).mpr hy⟩

def packetMap : A.sys.Map B.sys where
  point := (pointEq N M h).toEmbedding
  tag := (tagEq N M h).toEmbedding
  mapMem := fun h₀ => (incidence_iff N M h).mpr h₀
  mapEdge := fun h₀ => (edge_iff N M h).mpr h₀
  reflectEdge := fun _ _ h₀ => (edge_iff N M h).mp h₀

theorem packetMap_onto : OntoMembers (packetMap N M h) := by
  intro t
  ext v
  obtain ⟨x,rfl⟩ := (pointEq N M h).surjective v
  exact (incidence_iff N M h).trans ⟨fun h₀ => ⟨x,h₀,rfl⟩,fun ⟨y,hy,he⟩ =>
    (pointEq N M h).injective he ▸ hy⟩

theorem packetMap_center : (packetMap N M h).point A.parent = B.parent :=
  M.point.injective ((pointEq_code N M h A.parent).trans (congrArg Diagram.center h))

theorem packetMap_fills (x : A.points) :
    FillsStar A.sys.graph B.sys.graph (packetMap N M h).point x := by
  ext v
  obtain ⟨y,rfl⟩ := (pointEq N M h).surjective v
  constructor
  · rintro ⟨z,hz,he⟩
    have he' : z = y := (pointEq N M h).injective he
    subst z
    exact (packetMap N M h).graphHom.map_adj hz
  · intro hy
    obtain ⟨t,ht⟩ := iSup_adj.mp hy
    obtain ⟨t,rfl⟩ := (tagEq N M h).surjective t
    exact ⟨y,iSup_adj.mpr ⟨t,(edge_iff N M h).mp ht⟩,rfl⟩

theorem mark_iff (hb : ℵ₀ ≤ b) (x : A.points) (d : DegreeCode κ) :
    B.exit (pointEq N M h x) = some d ↔ A.exit x = some d := by
  have he := congrArg Diagram.mark h
  constructor
  · intro h₀
    let i : InfLevel κ := ⟨d,hb.trans (B.exitAbove _ _ h₀)⟩
    have hh : (N.point x,i) ∈ (diagram M).mark := ⟨_,h₀,pointEq_code N M h x⟩
    rw [← he] at hh
    obtain ⟨y,hy,hX⟩ := hh
    exact N.point.injective hX ▸ hy
  · intro h₀
    let i : InfLevel κ := ⟨d,hb.trans (A.exitAbove _ _ h₀)⟩
    have hh : (N.point x,i) ∈ (diagram N).mark := ⟨x,h₀,rfl⟩
    rw [he] at hh
    obtain ⟨y,hy,hX⟩ := hh
    exact M.point.injective (hX.trans (pointEq_code N M h x).symm) ▸ hy

def equal_diagram_emb (hb : ℵ₀ ≤ b) : A.Emb B := by
  let f := packetMap N M h
  have hL (x : A.points) : B.exit (f.point x) = A.exit x := by
    apply Option.ext
    intro d
    exact mark_iff N M h hb x d
  refine ⟨f,packetMap_onto N M h,packetMap_center N M h,hL,?_,fun x _ _ => packetMap_fills N M h x⟩
  intro x _
  unfold Packet.q
  rw [hL]
  cases hz : A.exit x with
  | some x => rfl
  | none =>
    apply Cardinal.mk_congr
    exact (outgoingOfFullStar f A.inTag B.inTag B.acyclic x
      (by
        have he := incoming_respects_rooted_map f A.parent A.connected B.connected B.acyclic x
        have hR : f.point A.parent = B.parent := packetMap_center N M h
        rw [hR] at he
        exact he)
      (packetMap_fills N M h x)).symm

#print axioms equal_diagram_emb
end
end IU.Root.BlockIncidence.WholeStar.Body
