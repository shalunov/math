import PowerGroup16412

/-! Transport the direct product law along an internal bijection.
The resulting operations are genuine set graphs in the same model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {G H : GroupCode M} {f k d : M.obj}

structure Coords (G H : GroupCode M) (f k d : M.obj) : Prop where
  dom : M.Product G.carrier H.carrier d
  graph : M.Map f d k
  inj : M.InjOn f d
  onto : M.Onto f d k

namespace Coords
variable (C : Coords G H f k d)
include C

theorem bound {x u} (hx : M.mem x G.carrier) (hu : M.mem u H.carrier) :
    M.mem (M.productAt f x u) k :=
  (C.graph.2 _ ((C.dom _).mpr ⟨_,_,hx,hu,rfl⟩)).1

theorem pair {x u} (hx : M.mem x G.carrier) (hu : M.mem u H.carrier) :
    MulAt M f x u (M.productAt f x u) :=
  ⟨_,rfl,(C.graph.2 _ ((C.dom _).mpr ⟨_,_,hx,hu,rfl⟩)).2⟩

theorem decompose {a} (ha : M.mem a k) :
    ∃ x u, M.mem x G.carrier ∧ M.mem u H.carrier ∧ M.productAt f x u = a := by
  obtain ⟨p,hp,e⟩ := C.onto _ ha
  obtain ⟨x,u,hx,hu,rfl⟩ := (C.dom _).mp hp
  exact ⟨_,_,hx,hu,e⟩

theorem unique {x u y v a} (h : MulAt M f x u a) (h' : MulAt M f y v a) :
    x = y ∧ u = v :=
  ordered_inj (M := M) (C.inj _ _ (pair_domain C.graph (at_mul h)).1
    (pair_domain C.graph (at_mul h')).1
    ((map_at C.graph (at_mul h)).trans (map_at C.graph (at_mul h')).symm))

theorem multiply {B} (hb : M.Product k k B) :
    ∃ m, M.Map m B k ∧ ∀ x u y v, M.mem x G.carrier → M.mem u H.carrier →
      M.mem y G.carrier → M.mem v H.carrier →
      M.productAt m (M.productAt f x u) (M.productAt f y v) =
        M.productAt f (G.prod x y) (H.prod u v) := by
  obtain ⟨r,hr⟩ := M.relate B k (push f (push G.mul (M.env H.mul)))
    (fun s => ∃ a b x u y v z w, s 0 = M.ordered a b ∧
      MulAt M (s 2) x u a ∧ MulAt M (s 2) y v b ∧
      MulAt M (s 3) x y z ∧ MulAt M (s 4) u v w ∧ MulAt M (s 2) z w (s 1))
    (by repeat' first | apply dMul | apply D.orderedEq | apply D.both | apply D.some)
  obtain ⟨m,hm,he⟩ := select hr (by
    intro t ht
    obtain ⟨a,b,ha,hb',rfl⟩ := (hb _).mp ht
    obtain ⟨x,u,hx,hu,rfl⟩ := C.decompose ha
    obtain ⟨y,v,hy,hv,rfl⟩ := C.decompose hb'
    exact ⟨_,C.bound (prod_mem G hx hy) (prod_mem H hu hv),_,_,_,_,_,_,_,_,rfl,
      C.pair hx hu,C.pair hy hv,prod_graph G hx hy,prod_graph H hu hv,
      C.pair (prod_mem G hx hy) (prod_mem H hu hv)⟩)
  refine ⟨m,hm,?_⟩
  intro x u y v hx hu hy hv
  obtain ⟨a,b,i,j,l,n,z,w,e,h₁,h₂,h₃,h₄,h₅⟩ :=
    he _ ((hb _).mpr ⟨_,_,C.bound hx hu,C.bound hy hv,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  obtain ⟨rfl,rfl⟩ := C.unique (C.pair hx hu) h₁
  obtain ⟨rfl,rfl⟩ := C.unique (C.pair hy hv) h₂
  rw [prod_unique G h₃,prod_unique H h₄]
  exact (value_mul (M := M) C.graph h₅).symm

theorem invert :
    ∃ m, M.Map m k k ∧ ∀ x u, M.mem x G.carrier → M.mem u H.carrier →
      M.app m (M.productAt f x u) = M.productAt f (G.inverse x) (H.inverse u) := by
  obtain ⟨r,hr⟩ := M.relate k k (push f (push G.inv (M.env H.inv)))
    (fun s => ∃ x u y v, MulAt M (s 2) x u (s 0) ∧ M.atPair (s 3) x y ∧
      M.atPair (s 4) u v ∧ MulAt M (s 2) y v (s 1))
    (by repeat' first | apply dMul | apply D.atPair | apply D.both | apply D.some)
  obtain ⟨m,hm,he⟩ := select hr (by
    intro a ha
    obtain ⟨x,u,hx,hu,rfl⟩ := C.decompose ha
    obtain ⟨xi,hxi⟩ := G.unary.2 x hx
    obtain ⟨ui,hui⟩ := H.unary.2 u hu
    exact ⟨_,C.bound xi ui,_,_,_,_,C.pair hx hu,hxi,hui,C.pair xi ui⟩)
  refine ⟨m,hm,?_⟩
  intro x u hx hu
  obtain ⟨i,j,y,v,h₁,h₂,h₃,h₄⟩ := he _ (C.bound hx hu)
  obtain ⟨rfl,rfl⟩ := C.unique (C.pair hx hu) h₁
  unfold GroupCode.inverse
  rw [map_at G.unary h₂,map_at H.unary h₃]
  exact (value_mul (M := M) C.graph h₄).symm

end Coords
end IU16410.Spectrum
