import InternalCentralPool16410
import SINNeighborhood16410

/-! Same-model consumer of the actual omitted bipartite test and the
actual Heisenberg generator table. A homomorphism retaining the
distinguished element creates the forbidden *internal graph* labeling. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7200000

namespace IU16410.CentralPool
open ZFCModel
open SINMetric (product_mem inverse_mem inverse_product)
variable {M : ZFCModel.{0}}

def OmittedBipartite (P R I J E : M.obj) : Prop :=
  ¬ ∃ f g, M.Map f I P ∧ M.Map g J P ∧
    ∀ i j, M.mem i I → M.mem j J → (M.atPair E i j ↔ M.atPair R (M.app f i) (M.app g j))

structure GuestIncidence (S : GroupCode M) (I J E z l r : M.obj) : Prop where
  left : M.Map l I S.carrier
  right : M.Map r J S.carrier
  hit : ∀ i j, M.mem i I → M.mem j J → M.atPair E i j →
    S.comm (M.app l i) (M.app r j) = z
  miss : ∀ i j, M.mem i I → M.mem j J → ¬M.atPair E i j →
    S.comm (M.app l i) (M.app r j) = S.id

private theorem mul_assoc (H : GroupCode M) {x y z : M.obj}
    (hx : M.mem x H.carrier) (hy : M.mem y H.carrier) (hz : M.mem z H.carrier) :
    H.prod (H.prod x y) z = H.prod x (H.prod y z) := H.assoc _ _ _ hx hy hz

private theorem unitL (H : GroupCode M) {x : M.obj} (hx : M.mem x H.carrier) :
    H.prod H.id x = x := (H.unit_law x hx).1
private theorem unitR (H : GroupCode M) {x : M.obj} (hx : M.mem x H.carrier) :
    H.prod x H.id = x := (H.unit_law x hx).2
private theorem invL (H : GroupCode M) {x : M.obj} (hx : M.mem x H.carrier) :
    H.prod (H.inverse x) x = H.id := (H.inv_law x hx).1
private theorem invR (H : GroupCode M) {x : M.obj} (hx : M.mem x H.carrier) :
    H.prod x (H.inverse x) = H.id := (H.inv_law x hx).2

theorem comm_unit_iff (H : GroupCode M) {x y : M.obj}
    (hx : M.mem x H.carrier) (hy : M.mem y H.carrier) :
    H.comm x y = H.id ↔ H.prod x y = H.prod y x := by
  unfold GroupCode.comm
  rw [← inverse_product H hy hx]
  let a := H.prod x y
  let b := H.prod y x
  have aC := product_mem H hx hy
  have bC := product_mem H hy hx
  change H.prod a (H.inverse b) = H.id ↔ a = b
  constructor
  · intro h
    calc
      a = H.prod a H.id := (unitR H aC).symm
      _ = H.prod a (H.prod (H.inverse b) b) := congrArg (H.prod a) (invL H bC).symm
      _ = H.prod (H.prod a (H.inverse b)) b := (mul_assoc H aC (inverse_mem H bC) bC).symm
      _ = H.prod H.id b := congrArg (fun s => H.prod s b) h
      _ = b := unitL H bC
  · intro e
    rw [e,invR H bC]

theorem hom_preserves_inverse {S H : GroupCode M} {f x : M.obj} (F : Hom S H f)
    (hx : M.mem x S.carrier) : M.app f (S.inverse x) = H.inverse (M.app f x) := by
  let a := M.app f x
  let b := M.app f (S.inverse x)
  have ha := (F.1.2 x hx).1
  have hb := (F.1.2 _ (inverse_mem S hx)).1
  have inv : H.prod b a = H.id :=
    (F.2.2 _ _ (inverse_mem S hx) hx).symm.trans ((congrArg (M.app f) (invL S hx)).trans F.2.1)
  calc
    b = H.prod b H.id := (unitR H hb).symm
    _ = H.prod b (H.prod a (H.inverse a)) := congrArg (H.prod b) (invR H ha).symm
    _ = H.prod (H.prod b a) (H.inverse a) := (mul_assoc H hb ha (inverse_mem H ha)).symm
    _ = H.prod H.id (H.inverse a) := congrArg (fun s => H.prod s (H.inverse a)) inv
    _ = H.inverse a := unitL H (inverse_mem H ha)

theorem hom_preserves_comm {S H : GroupCode M} {f x y : M.obj} (F : Hom S H f)
    (hx : M.mem x S.carrier) (hy : M.mem y S.carrier) :
    M.app f (S.comm x y) = H.comm (M.app f x) (M.app f y) := by
  unfold GroupCode.comm
  rw [F.2.2 _ _ (product_mem S hx hy) (product_mem S (inverse_mem S hx) (inverse_mem S hy)),
    F.2.2 _ _ hx hy,F.2.2 _ _ (inverse_mem S hx) (inverse_mem S hy),hom_preserves_inverse F hx,
    hom_preserves_inverse F hy]

private theorem pool_edge_same {A : HostList M} {P R i x y : M.obj}
    (Rho : Pool A P R) (hi : M.mem i A.index)
    (hx : M.mem x (A.entry i).carrier) (hy : M.mem y (A.entry i).carrier) :
    M.atPair R (M.ordered i x) (M.ordered i y) ↔ (A.entry i).prod x y ≠ (A.entry i).prod y x := by
  constructor
  · intro e
    obtain ⟨j,u,v,_,_,_,lx,ry,ne⟩ := (Rho.edge _ _).mp e
    obtain ⟨ij,xu⟩ := ordered_inj lx
    obtain ⟨_,yv⟩ := ordered_inj ry
    subst j u v
    exact ne
  · exact fun h => (Rho.edge _ _).mpr ⟨i,x,y,hi,hx,hy,rfl,rfl,h⟩

private theorem pool_tagged_image {A : HostList M} {P R i I l f : M.obj}
    (Rho : Pool A P R) (S : GroupCode M) (hi : M.mem i A.index)
    (L : M.Map l I S.carrier) (F : Hom S (A.entry i) f) :
    ∃ h, M.Map h I P ∧ ∀ j, M.mem j I → M.app h j = M.ordered i (M.app f (M.app l j)) := by
  obtain ⟨r,hr⟩ := M.relate I P (push i (push l (M.env f)))
    (fun s => ∃ u v, s 1 = M.ordered (s 2) v ∧ M.atPair (s 3) (s 0) u ∧ M.atPair (s 4) u v)
    (by sets16410)
  change M.Rel I P r (fun j z => ∃ u v, z = M.ordered i v ∧ M.atPair l j u ∧ M.atPair f u v) at hr
  obtain ⟨rm,read⟩ := Rel.map hr (fun j hj => by
    have uS := (L.2 j hj).1
    have vH := (F.1.2 _ uS).1
    refine ⟨_,(Rho.tagged _).mpr ⟨i,_,hi,vH,rfl⟩,
      ⟨_,_,rfl,(L.2 _ hj).2,(F.1.2 _ uS).2⟩,?_⟩
    rintro _ _ ⟨u,v,rfl,lu,fv⟩
    rw [← map_at F.1 fv,← map_at L lu])
  refine ⟨r,rm,fun j hj => ?_⟩
  obtain ⟨u,v,e,lu,fv⟩ := read j hj
  exact e.trans (congrArg (M.ordered i) ((map_at F.1 fv).symm.trans
    (congrArg (M.app f) (map_at L lu).symm)))

/-- The central-killing receiver uses actual homomorphism graphs and
constructs the forbidden actual label maps into the pooled host. -/
theorem common_central_kill {A : HostList M} {P R I J E z l r : M.obj}
    (Rho : Pool A P R) (S : GroupCode M) (guest : GuestIncidence S I J E z l r)
    (obstruction : OmittedBipartite P R I J E) :
    ∀ i, M.mem i A.index → ∀ f, Hom S (A.entry i) f → M.app f z = (A.entry i).id := by
  intro i hi f F
  apply Classical.byContradiction
  intro survives
  obtain ⟨L,Lmap,Lread⟩ := pool_tagged_image Rho S hi guest.left F
  obtain ⟨R',Rmap,Rread⟩ := pool_tagged_image Rho S hi guest.right F
  refine obstruction ⟨L,R',Lmap,Rmap,fun a b ha hb => ?_⟩
  rw [Lread a ha,Rread b hb]
  have xS := (guest.left.2 a ha).1
  have yS := (guest.right.2 b hb).1
  have xH := (F.1.2 _ xS).1
  have yH := (F.1.2 _ yS).1
  have c := hom_preserves_comm F xS yS
  rw [pool_edge_same Rho hi xH yH]
  have commEq := comm_unit_iff (A.entry i) xH yH
  have lift : M.atPair E a b ↔ (A.entry i).comm (M.app f (M.app l a)) (M.app f (M.app r b)) ≠ (A.entry i).id := by
    rw [← c]
    constructor
    · intro yes eq
      exact survives ((congrArg (M.app f) (guest.hit a b ha hb yes)).symm.trans eq)
    · intro ne
      exact Classical.byContradiction fun no =>
        ne ((congrArg (M.app f) (guest.miss a b ha hb no)).trans F.2.1)
  exact lift.trans ⟨fun h eq => h (commEq.mpr eq),fun h eq => h (commEq.mp eq)⟩


end IU16410.CentralPool

#print axioms IU16410.CentralPool.hom_preserves_comm
#print axioms IU16410.CentralPool.common_central_kill
