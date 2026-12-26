import InternalHeisenbergAxis16410
import FiniteConditions16410

/-! Fully internal free finite-support axes. An axis is the set of actual
maps into the chosen coefficient group with genuinely finite support,
including all internally finite nonstandard support sizes. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10500000

namespace IU16410.CentralPool.FiniteAxes
open ZFCModel
open SINMetric (product_mem inverse_mem)
open Heisenberg (assoc unitL unitR invL invR Abelian)
variable {M : ZFCModel.{0}}

def IsSupport (M : ZFCModel.{0}) (I f e X : M.obj) : Prop :=
  ∀ x, M.mem x X ↔ M.mem x I ∧ ∃ y, M.atPair f x y ∧ y ≠ e

theorem dIsSupport (M : ZFCModel.{0}) (I f e X : Nat) :
    M.D (fun s => IsSupport M (s I) (s f) (s e) (s X)) := by unfold IsSupport; sets16410

def SmallSupport (M : ZFCModel.{0}) (I f e omega : M.obj) : Prop :=
  ∃ X n, M.mem n omega ∧ M.Equinum X n ∧ IsSupport M I f e X

theorem dSmallSupport (M : ZFCModel.{0}) (I f e omega : Nat) :
    M.D (fun s => SmallSupport M (s I) (s f) (s e) (s omega)) := by
  unfold SmallSupport
  exact D.some (D.some ((D.atom M 0 (omega+2)).both
    ((D.equi M 1 0).both (dIsSupport M (I+2) (f+2) (e+2) 1))))

def Vector (G : GroupCode M) (I f : M.obj) : Prop :=
  M.Map f I G.carrier ∧ SmallSupport M I f G.id M.omega

theorem support_exists (M : ZFCModel.{0}) (I f e : M.obj) : ∃ X, IsSupport M I f e X :=
  M.cut I (push f (M.env e))
    (fun s => ∃ y, M.atPair (s 1) (s 0) y ∧ y ≠ s 2) (by sets16410)

theorem support_iff {G : GroupCode M} {I f X : M.obj}
    (fm : M.Map f I G.carrier) (S : IsSupport M I f G.id X) (i : M.obj) :
    M.mem i X ↔ M.mem i I ∧ M.app f i ≠ G.id := by
  refine (S i).trans (and_congr_right fun hi => ⟨?_,?_⟩)
  · rintro ⟨y,e,ne⟩
    exact (map_at fm e).symm ▸ ne
  · exact fun h => ⟨_,(fm.2 i hi).2,h⟩

theorem vector_space (G : GroupCode M) (I : M.obj) :
    ∃ V, ∀ f, M.mem f V ↔ Vector G I f := by
  obtain ⟨F,hF⟩ := M.map_space I G.carrier
  obtain ⟨V,hV⟩ := M.cut F (push I (push G.id (M.env M.omega)))
    (fun s => SmallSupport M (s 1) (s 0) (s 2) (s 3)) (dSmallSupport M 1 0 2 3)
  exact ⟨V,fun f => (hV f).trans (and_congr_left fun _ => hF f)⟩

private def Lookup (M : ZFCModel.{0}) (m x y z : M.obj) : Prop :=
  ∃ p, p = M.ordered x y ∧ M.atPair m p z

private theorem dLookup (M : ZFCModel.{0}) (m x y z : Nat) :
    M.D (fun s => Lookup M (s m) (s x) (s y) (s z)) := by unfold Lookup; sets16410

private theorem lookup_iff (G : GroupCode M) {x y z : M.obj}
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    Lookup M G.mul x y z ↔ G.prod x y = z := by
  obtain ⟨P,hP,f⟩ := G.binary
  exact ⟨fun ⟨_,rfl,p⟩ => map_at f p,
    fun p => ⟨_,rfl,p ▸ (f.2 _ ((hP _).mpr ⟨x,y,hx,hy,rfl⟩)).2⟩⟩

theorem zero_vector {G : GroupCode M} (I : M.obj) :
    ∃ e, Vector G I e ∧ ∀ i, M.mem i I → M.app e i = G.id := by
  obtain ⟨r,hr⟩ := M.relate I G.carrier (M.env G.id) (fun s => s 1 = s 2) (by sets16410)
  obtain ⟨rm,rr⟩ := Rel.map hr (fun _ _ => ⟨_,G.unit_mem,rfl,fun _ _ e => e⟩)
  refine ⟨r,⟨rm,M.empty,M.empty,M.laws.infinity.1.1,
    antisymm (M.refl_bound _) (M.refl_bound _),?_⟩,rr⟩
  intro x
  refine ⟨fun h => (M.laws.empty_spec _ h).elim,?_⟩
  rintro ⟨hi,y,xy,ne⟩
  exact (ne ((map_at rm xy).symm.trans (rr _ hi))).elim

private def ProductVector (M : ZFCModel.{0}) (f g h I mul : M.obj) : Prop :=
  ∀ i x y z, M.mem i I → M.atPair f i x → M.atPair g i y → M.atPair h i z → Lookup M mul x y z

private theorem dProductVector (M : ZFCModel.{0}) (f g h I mul : Nat) :
    M.D (fun s => ProductVector M (s f) (s g) (s h) (s I) (s mul)) := by
  unfold ProductVector
  repeat first | apply dLookup | apply D.every | apply D.imp | apply D.atom | apply D.atPair

private theorem vector_product {G : GroupCode M} {I f g : M.obj} (F : Vector G I f) (G' : Vector G I g) :
    ∃ h, Vector G I h ∧ ProductVector M f g h I G.mul := by
  obtain ⟨r,hr⟩ := M.relate I G.carrier (push f (push g (M.env G.mul)))
    (fun s => ∃ x y, M.atPair (s 2) (s 0) x ∧ M.atPair (s 3) (s 0) y ∧ Lookup M (s 4) x y (s 1))
    (D.some (D.some ((D.atPair M 7 2 1).both ((D.atPair M 8 2 0).both (dLookup M 9 1 0 3)))))
  change M.Rel I G.carrier r (fun i z => ∃ x y, M.atPair f i x ∧ M.atPair g i y ∧ Lookup M G.mul x y z) at hr
  obtain ⟨h,hm,read⟩ := select hr (fun i hi => by
    have fx := (F.1.2 _ hi).1
    have gy := (G'.1.2 _ hi).1
    exact ⟨_,product_mem G fx gy,_,_,(F.1.2 _ hi).2,(G'.1.2 _ hi).2,(lookup_iff G fx gy).mpr rfl⟩)
  have prod (i) (hi : M.mem i I) : M.app h i = G.prod (M.app f i) (M.app g i) := by
    obtain ⟨x,y,fx,gy,p⟩ := read i hi
    exact ((lookup_iff G (pair_domain F.1 fx).2 (pair_domain G'.1 gy).2).mp p).symm.trans
      (by rw [map_at F.1 fx,map_at G'.1 gy])
  obtain ⟨X,m,hmX,eX,hX⟩ := F.2
  obtain ⟨Y,n,hnY,eY,hY⟩ := G'.2
  obtain ⟨P,hP⟩ := support_exists M I h G.id
  have sub : M.sub P (M.sUnion (M.pair X Y)) := by
    intro i ip
    obtain ⟨hi,notUnit⟩ := (support_iff hm hP i).mp ip
    by_cases xi : M.mem i X
    · exact (M.laws.union_spec _ _).mpr ⟨X,(M.laws.pair_spec _ _ _).mpr (.inl rfl),xi⟩
    by_cases yi : M.mem i Y
    · exact (M.laws.union_spec _ _).mpr ⟨Y,(M.laws.pair_spec _ _ _).mpr (.inr rfl),yi⟩
    · have x0 : M.app f i = G.id := Classical.byContradiction fun bad =>
        xi ((support_iff F.1 hX i).mpr ⟨hi,bad⟩)
      have y0 : M.app g i = G.id := Classical.byContradiction fun bad =>
        yi ((support_iff G'.1 hY i).mpr ⟨hi,bad⟩)
      exact (notUnit ((prod i hi).trans (by rw [x0,y0,unitL G G.unit_mem]))).elim
  obtain ⟨p,hp,eq⟩ := finite_sub sub (finite_union ⟨m,hmX,eX⟩ ⟨n,hnY,eY⟩)
  refine ⟨h,⟨hm,P,p,hp,eq,hP⟩,fun i x y z hi fx gy hz => ?_⟩
  have e := (prod i hi).symm.trans (map_at hm hz)
  rw [map_at F.1 fx,map_at G'.1 gy] at e
  exact (lookup_iff G (pair_domain F.1 fx).2 (pair_domain G'.1 gy).2).mpr e

private def InverseVector (M : ZFCModel.{0}) (f g I inv : M.obj) : Prop :=
  ∀ i x y, M.mem i I → M.atPair f i x → M.atPair g i y → M.atPair inv x y

private theorem dInverseVector (M : ZFCModel.{0}) (f g I inv : Nat) :
    M.D (fun s => InverseVector M (s f) (s g) (s I) (s inv)) := by unfold InverseVector; sets16410

private theorem vector_inverse {G : GroupCode M} {I f : M.obj} (F : Vector G I f) :
    ∃ h, Vector G I h ∧ InverseVector M f h I G.inv := by
  obtain ⟨r,hr⟩ := M.relate I G.carrier (push f (M.env G.inv))
    (fun s => ∃ x, M.atPair (s 2) (s 0) x ∧ M.atPair (s 3) x (s 1)) (by sets16410)
  change M.Rel I G.carrier r (fun i z => ∃ x, M.atPair f i x ∧ M.atPair G.inv x z) at hr
  obtain ⟨h,hm,read⟩ := select hr (fun i hi =>
    ⟨_,(G.unary.2 _ (F.1.2 _ hi).1).1,_,(F.1.2 _ hi).2,(G.unary.2 _ (F.1.2 _ hi).1).2⟩)
  have ev (i) (hi : M.mem i I) : M.app h i = G.inverse (M.app f i) := by
    obtain ⟨x,p,q⟩ := read i hi
    exact (map_at G.unary q).symm.trans (congrArg G.inverse (map_at F.1 p).symm)
  obtain ⟨X,n,hn,eq,hX⟩ := F.2
  obtain ⟨P,hP⟩ := support_exists M I h G.id
  have sub : M.sub P X := by
    intro i hi
    obtain ⟨inI,nz⟩ := (support_iff hm hP i).mp hi
    refine (support_iff F.1 hX i).mpr ⟨inI,fun e => nz ?_⟩
    exact (ev i inI).trans ((congrArg G.inverse e).trans (SINMetric.inverse_identity G))
  obtain ⟨p,hp,ep⟩ := finite_sub sub ⟨n,hn,eq⟩
  refine ⟨h,⟨hm,P,p,hp,ep,hP⟩,fun i x y hi fx hy => ?_⟩
  have e : G.inverse x = y := ((congrArg G.inverse (map_at F.1 fx)).symm.trans (ev i hi).symm).trans
    (map_at hm hy)
  exact e ▸ (G.unary.2 _ (pair_domain F.1 fx).2).2

structure Axis (G A : GroupCode M) (I : M.obj) : Prop where
  carrier : ∀ f, M.mem f A.carrier ↔ Vector G I f
  zero : ∀ i, M.mem i I → M.app A.id i = G.id
  add : ∀ x y i, M.mem x A.carrier → M.mem y A.carrier → M.mem i I →
    M.app (A.prod x y) i = G.prod (M.app x i) (M.app y i)
  neg : ∀ x i, M.mem x A.carrier → M.mem i I →
    M.app (A.inverse x) i = G.inverse (M.app x i)

theorem finite_axis (G : GroupCode M) (I : M.obj) : ∃ A : GroupCode M, Axis G A I := by
  obtain ⟨V,vRead⟩ := vector_space G I
  obtain ⟨e,eV,e0⟩ := zero_vector (G := G) I
  obtain ⟨P,hP⟩ := M.cartesian V V
  obtain ⟨r,hr⟩ := M.relate P V (push I (M.env G.mul))
    (fun s => ∃ x y, s 0 = M.ordered x y ∧ ProductVector M x y (s 1) (s 2) (s 3))
    (D.some (D.some ((D.orderedEq M 2 1 0).both (dProductVector M 1 0 3 7 8))))
  change M.Rel P V r (fun p z => ∃ x y, p = M.ordered x y ∧ ProductVector M x y z I G.mul) at hr
  obtain ⟨m,mm,mr⟩ := select hr (fun p hp => by
    obtain ⟨x,y,hx,hy,rfl⟩ := (hP p).mp hp
    obtain ⟨z,zV,hit⟩ := vector_product ((vRead _).mp hx) ((vRead _).mp hy)
    exact ⟨z,(vRead _).mpr zV,x,y,rfl,hit⟩)
  obtain ⟨t,ht⟩ := M.relate V V (push I (M.env G.inv))
    (fun s => InverseVector M (s 0) (s 1) (s 2) (s 3)) (dInverseVector M 0 1 5 6)
  change M.Rel V V t (fun x y => InverseVector M x y I G.inv) at ht
  obtain ⟨v,vm,vr⟩ := select ht (fun x hx => by
    obtain ⟨y,yV,ih⟩ := vector_inverse ((vRead _).mp hx)
    exact ⟨y,(vRead _).mpr yV,ih⟩)
  let Aprod x y := M.productAt m x y
  let Ainv x := M.app v x
  have eP := (vRead e).mpr eV
  have xv (x) (hx : M.mem x V) := ((vRead x).mp hx).1
  have prodV (x y) (hx : M.mem x V) (hy : M.mem y V) : M.mem (Aprod x y) V :=
    (mm.2 _ ((hP _).mpr ⟨x,y,hx,hy,rfl⟩)).1
  have invV (x) (hx : M.mem x V) : M.mem (Ainv x) V := (vm.2 _ hx).1
  have ap (x y i) (hx : M.mem x V) (hy : M.mem y V) (hi : M.mem i I) :
      M.app (Aprod x y) i = G.prod (M.app x i) (M.app y i) := by
    obtain ⟨a,b,p,h⟩ := mr _ ((hP _).mpr ⟨x,y,hx,hy,rfl⟩)
    obtain ⟨rfl,rfl⟩ := ordered_inj p
    exact ((lookup_iff G ((xv x hx).2 _ hi).1 ((xv y hy).2 _ hi).1).mp
      (h _ _ _ _ hi ((xv x hx).2 _ hi).2 ((xv y hy).2 _ hi).2
        ((xv _ (prodV x y hx hy)).2 _ hi).2)).symm
  have ai (x i) (hx : M.mem x V) (hi : M.mem i I) :
      M.app (Ainv x) i = G.inverse (M.app x i) :=
    (map_at G.unary (vr _ hx _ _ _ hi ((xv x hx).2 _ hi).2 ((xv _ (invV x hx)).2 _ hi).2)).symm
  have assocA (x y z) (hx : M.mem x V) (hy : M.mem y V) (hz : M.mem z V) :
      Aprod (Aprod x y) z = Aprod x (Aprod y z) := by
    apply M.map_ext (xv _ (prodV _ _ (prodV x y hx hy) hz)) (xv _ (prodV _ _ hx (prodV y z hy hz)))
    intro i hi
    rw [ap _ _ _ (prodV x y hx hy) hz hi,ap _ _ _ hx hy hi,ap _ _ _ hx (prodV y z hy hz) hi,
      ap _ _ _ hy hz hi,assoc G ((xv _ hx).2 _ hi).1 ((xv _ hy).2 _ hi).1 ((xv _ hz).2 _ hi).1]
  have unitA (x) (hx : M.mem x V) : Aprod e x = x ∧ Aprod x e = x := by
    constructor
    · apply M.map_ext (xv _ (prodV _ _ eP hx)) (xv _ hx)
      intro i hi
      rw [ap _ _ _ eP hx hi,e0 _ hi,unitL G ((xv _ hx).2 _ hi).1]
    · apply M.map_ext (xv _ (prodV _ _ hx eP)) (xv _ hx)
      intro i hi
      rw [ap _ _ _ hx eP hi,e0 _ hi,unitR G ((xv _ hx).2 _ hi).1]
  have invA (x) (hx : M.mem x V) : Aprod (Ainv x) x = e ∧ Aprod x (Ainv x) = e := by
    constructor
    · apply M.map_ext (xv _ (prodV _ _ (invV _ hx) hx)) (xv _ eP)
      intro i hi
      rw [ap _ _ _ (invV _ hx) hx hi,ai _ _ hx hi,e0 _ hi,invL G ((xv _ hx).2 _ hi).1]
    · apply M.map_ext (xv _ (prodV _ _ hx (invV _ hx))) (xv _ eP)
      intro i hi
      rw [ap _ _ _ hx (invV _ hx) hi,ai _ _ hx hi,e0 _ hi,invR G ((xv _ hx).2 _ hi).1]
  let A : GroupCode M := ⟨V,m,e,v,eP,⟨P,hP,mm⟩,vm,assocA,unitA,invA⟩
  exact ⟨A,vRead,e0,ap,ai⟩

theorem axis_abelian {G A : GroupCode M} {I : M.obj} (H : Axis G A I) (c : Abelian G) :
    Abelian A := by
  intro x y hx hy
  have f := ((H.carrier _).mp hx).1
  have g := ((H.carrier _).mp hy).1
  apply M.map_ext ((H.carrier _).mp (product_mem A hx hy)).1 ((H.carrier _).mp (product_mem A hy hx)).1
  intro i hi
  rw [H.add _ _ _ hx hy hi,H.add _ _ _ hy hx hi,c _ _ (f.2 _ hi).1 (g.2 _ hi).1]

end IU16410.CentralPool.FiniteAxes

#print axioms IU16410.CentralPool.FiniteAxes.finite_axis
#print axioms IU16410.CentralPool.FiniteAxes.axis_abelian
