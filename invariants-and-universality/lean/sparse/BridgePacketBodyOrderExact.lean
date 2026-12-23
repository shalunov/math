module
public import BridgePacketBodyMapExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.ForestMenus
open OpenMenu MenuNormalization
noncomputable section
variable {κ b : Cardinal.{u}} {A B : BridgePacket κ b}

structure BodyMap (A B : BridgePacket κ b) where
  hom : bodyGraph A →g bodyGraph B
  inj : Function.Injective hom
  root : hom (bodyRoot A) = bodyRoot B
  labels : ∀ x : bodySet A, B.exit (hom x).val = A.exit x.val
  weight : ∀ x : bodySet A, B.q (hom x).val = A.q x.val
  full : ∀ x : bodySet A, A.wanted x.val ≤ 2 → FillsStar (bodyGraph A) (bodyGraph B) hom x

def BodyMap.restrict (e : A.Emb B) : BodyMap A B where
  hom := ⟨fun x => ⟨e.map.point x.val,e.outside x.property⟩,fun h => e.map.graphHom.map_adj h⟩
  inj := fun _ _ h => Subtype.ext (e.map.point.injective (congrArg Subtype.val h))
  root := by
    apply Subtype.ext
    change e.map.point (bodyRoot A).val = (bodyRoot B).val
    apply ext_neighbor_unique B ?_ (bodyRoot_adj B)
    exact e.root ▸ e.map.graphHom.map_adj (bodyRoot_adj A)
  labels := fun x => e.labels x.val
  weight := fun x => e.weights x.val x.property
  full := by
    intro x hx
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact e.map.graphHom.map_adj hz
    · intro hy
      obtain ⟨z,hz,he⟩ := (e.full x.val x.property hx).symm ▸
        (show y.val ∈ B.sys.graph.neighborSet (e.map.point x.val) from hy)
      have hn : z ≠ A.parent := fun hz => y.property (he.symm.trans (hz ▸ e.root))
      exact ⟨⟨z,hn⟩,hz,Subtype.ext he⟩

def BodyMap.point (e : BodyMap A B) (x : A.points) : B.points :=
  if h : x = A.parent then B.parent else (e.hom ⟨x,h⟩).val

@[simp] theorem BodyMap.point_at_parent (e : BodyMap A B) : e.point A.parent = B.parent := by
  simp [BodyMap.point]

@[simp] theorem BodyMap.point_at_body (e : BodyMap A B) (x : bodySet A) :
    e.point x.val = (e.hom x).val := by
  unfold BodyMap.point
  rw [dite_eq_right (show x.val ≠ A.parent from x.property)]

theorem BodyMap.point_inj (e : BodyMap A B) : Function.Injective e.point := by
  intro x y h
  by_cases hx : x = A.parent
  · subst x
    by_cases hy : y = A.parent
    · exact hy.symm
    · have hyB := e.point_at_body ⟨y,hy⟩
      change e.point y = _ at hyB
      exact ((e.hom ⟨y,hy⟩).property ((hyB.symm.trans h.symm).trans e.point_at_parent)).elim
  · by_cases hy : y = A.parent
    · subst y
      have hxB := e.point_at_body ⟨x,hx⟩
      change e.point x = _ at hxB
      exact ((e.hom ⟨x,hx⟩).property ((hxB.symm.trans h).trans e.point_at_parent)).elim
    · have hh := (e.point_at_body ⟨x,hx⟩).symm.trans (h.trans (e.point_at_body ⟨y,hy⟩))
      exact congrArg Subtype.val (e.inj (Subtype.ext hh))

theorem BodyMap.parentEdge (e : BodyMap A B) {x : A.points} (h : A.sys.graph.Adj A.parent x) :
    B.sys.graph.Adj B.parent (e.point x) := by
  have he : x = (bodyRoot A).val := ext_neighbor_unique A h (bodyRoot_adj A)
  rw [he,e.point_at_body,e.root]
  exact bodyRoot_adj B

def BodyMap.extendedHom (e : BodyMap A B) : A.sys.graph →g B.sys.graph :=
  ⟨e.point,by
    intro x y h
    by_cases hx : x = A.parent
    · subst x
      rw [e.point_at_parent]
      exact e.parentEdge h
    · by_cases hy : y = A.parent
      · subst y
        rw [e.point_at_parent]
        exact (e.parentEdge h.symm).symm
      · have hh : (bodyGraph A).Adj ⟨x,hx⟩ ⟨y,hy⟩ := h
        have he := e.hom.map_adj hh
        have ha := e.point_at_body ⟨x,hx⟩
        have hb := e.point_at_body ⟨y,hy⟩
        exact ha.symm ▸ hb.symm ▸ (show B.sys.graph.Adj _ _ from he)⟩

def BodyMap.extend (e : BodyMap A B) : A.Emb B := by
  let f := transfer e.extendedHom e.point_inj
  refine ⟨f,transfer_onto _ _,e.point_at_parent,?_,?_,?_⟩
  · intro x
    by_cases hx : x = A.parent
    · subst x
      change B.exit (e.point A.parent) = A.exit A.parent
      rw [e.point_at_parent,B.parentLabel,A.parentLabel]
    · change B.exit (e.point x) = A.exit x
      rw [show e.point x = (e.hom ⟨x,hx⟩).val from e.point_at_body ⟨x,hx⟩]
      exact e.labels ⟨x,hx⟩
  · intro x hx
    change B.q (e.point x) = A.q x
    rw [show e.point x = (e.hom ⟨x,hx⟩).val from e.point_at_body ⟨x,hx⟩]
    exact e.weight ⟨x,hx⟩
  · intro x hx hw
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact e.extendedHom.map_adj hz
    · intro h
      change B.sys.graph.Adj (e.point x) y at h
      by_cases hy : y = B.parent
      · subst y
        have he : e.point x = (bodyRoot B).val := ext_neighbor_unique B h.symm (bodyRoot_adj B)
        have hr : e.point (bodyRoot A).val = (bodyRoot B).val := by rw [e.point_at_body,e.root]
        have hx' := e.point_inj (he.trans hr.symm)
        exact ⟨A.parent,hx'.symm ▸ (bodyRoot_adj A).symm,e.point_at_parent⟩
      · have he := e.point_at_body ⟨x,hx⟩
        have hBody : (bodyGraph B).Adj (e.hom ⟨x,hx⟩) ⟨y,hy⟩ := by
          change B.sys.graph.Adj (e.hom ⟨x,hx⟩).val y
          rw [← he]
          exact h
        obtain ⟨z,hz,he'⟩ := (e.full ⟨x,hx⟩ hw).symm ▸
          (show (⟨y,hy⟩ : bodySet B) ∈ (bodyGraph B).neighborSet (e.hom ⟨x,hx⟩) from hBody)
        exact ⟨z.val,hz,(e.point_at_body z).trans (congrArg Subtype.val he')⟩

theorem body_order_iff : Nonempty (BodyMap A B) ↔ A ≤ B :=
  ⟨fun ⟨f⟩ => ⟨f.extend⟩,fun ⟨f⟩ => ⟨BodyMap.restrict f⟩⟩

#print axioms body_order_iff
end
end IU.Root.BlockIncidence.ForestMenus
