import Heisenberg16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.Vec
open ZFCModel Modulus
universe u
variable {M : ZFCModel.{u}} {P : Modulus M} {θ C : M.obj} {E : Axes P θ}

def Carrier (E : Axes P θ) (C : M.obj) := ∀ z, M.mem z C ↔ ∃ a : Triple E, a.code=z

theorem carrier_small (E : Axes P θ) (h : M.InfiniteCard θ) :
    ∃ C, Carrier E C ∧ M.AtMost C θ := by
  obtain ⟨B,b⟩ := M.cartesian E.R.carrier P.p.val
  obtain ⟨A,a⟩ := M.cartesian E.L.carrier B
  have s := ZFCModel.trans (sub_bound (M.omega_ord.1 _ P.p.nat)) (sub_bound (inf_sub h))
  refine ⟨A,?_,product_low a h E.L.small (product_low b h E.R.small s)⟩
  intro w
  constructor
  · intro m
    obtain ⟨x,r,u,v,rfl⟩ := (a _).mp m
    obtain ⟨y,z,k,l,rfl⟩ := (b _).mp v
    obtain ⟨X,rfl⟩ := as_vec E.L.within u
    obtain ⟨Y,rfl⟩ := as_vec E.R.within k
    exact ⟨⟨X,Y,⟨⟨z,M.omega_ord.1 _ P.p.nat _ l⟩,l⟩,u,k⟩,rfl⟩
  · rintro ⟨v,rfl⟩
    exact (a _).mpr ⟨_,_,v.hx,(b _).mpr ⟨_,_,v.hy,v.z.lt,rfl⟩,rfl⟩

theorem Carrier.on (k : Carrier E C) (a : Triple E) : M.mem a.code C :=
  (k _).mpr ⟨a,rfl⟩

def Binary (P : Modulus M) (θ o w : M.obj) :=
  ∃ x : Vec P θ, ∃ y : Dual P θ, ∃ z : P.R, ∃ u : Vec P θ, ∃ v : Dual P θ, ∃ s : P.R,
    o=M.ordered (encode x y z) (encode u v s) ∧
      w=encode (x+u) (y+v) (z+s+v.atI x.code)
def Unary (P : Modulus M) (θ o w : M.obj) :=
  ∃ x : Vec P θ, ∃ y : Dual P θ, ∃ z : P.R,
    o=encode x y z ∧ w=encode (-x) (-y) (-z+y.atI x.code)

theorem binary_iff (a b : Triple E) (z : M.obj) :
    Binary P θ (M.ordered a.code b.code) z ↔ z=(a*b).code := by
  constructor
  · rintro ⟨x,y,c,u,v,s,e,p⟩
    obtain ⟨l,r⟩ := ordered_inj (M := M) e
    obtain ⟨rfl,rfl,rfl⟩ := encode_inj l
    obtain ⟨rfl,rfl,rfl⟩ := encode_inj r
    exact p
  · exact fun p => ⟨a.x,a.y,a.z,b.x,b.y,b.z,rfl,p⟩

theorem unary_iff (a : Triple E) (z : M.obj) :
    Unary P θ a.code z ↔ z=(a⁻¹).code := by
  constructor
  · rintro ⟨x,y,c,e,p⟩
    obtain ⟨rfl,rfl,rfl⟩ := encode_inj e
    exact p
  · exact fun p => ⟨a.x,a.y,a.z,rfl,p⟩

structure Realizes (E : Axes P θ) where
  G : GroupCode M
  carrier : Carrier E G.carrier
  small : M.AtMost G.carrier θ
  unit : G.id=(1 : Triple E).code
  mul : ∀ a b : Triple E, G.prod a.code b.code=(a*b).code
  inv : ∀ a : Triple E, G.inverse a.code=(a⁻¹).code

set_option maxHeartbeats 3000000 in
theorem realize (E : Axes P θ) (h : M.InfiniteCard θ) : Nonempty (Realizes E) := by
  obtain ⟨A,k,l⟩ := carrier_small E h
  obtain ⟨D,d⟩ := M.cartesian A A
  obtain ⟨m,r⟩ := M.defineRel D A (Binary P θ) (by unfold Binary encode; vec16410)
  obtain ⟨f,e⟩ := M.defineRel A A (Unary P θ) (by unfold Unary encode; vec16410)
  obtain ⟨mul,pm⟩ := r.map fun o u => by
    obtain ⟨a,b,v,w,rfl⟩ := (d _).mp u
    obtain ⟨x,rfl⟩ := (k _).mp v
    obtain ⟨y,rfl⟩ := (k _).mp w
    exact ⟨_,k.on (x*y),(binary_iff _ _ _).mpr rfl,
      fun z _ q => (binary_iff x y z).mp q⟩
  obtain ⟨inv,pi⟩ := e.map fun o u => by
    obtain ⟨x,rfl⟩ := (k _).mp u
    exact ⟨_,k.on (x⁻¹),(unary_iff _ _).mpr rfl,fun z _ q => (unary_iff x z).mp q⟩
  have product (a b : Triple E) : M.productAt m a.code b.code=(a*b).code :=
    (binary_iff a b _).mp (pm _ ((d _).mpr ⟨_,_,k.on a,k.on b,rfl⟩))
  have inverse (a : Triple E) : M.app f a.code=(a⁻¹).code :=
    (unary_iff a _).mp (pi _ (k.on a))
  refine ⟨⟨⟨A,m,(1 : Triple E).code,f,k.on _,⟨D,d,mul⟩,inv,?_,?_,?_⟩,
    k,l,rfl,product,inverse⟩⟩
  · intro x y z u v w
    obtain ⟨a,rfl⟩ := (k _).mp u
    obtain ⟨b,rfl⟩ := (k _).mp v
    obtain ⟨c,rfl⟩ := (k _).mp w
    rw [product,product,product,product,mul_assoc]
  · intro x u
    obtain ⟨a,rfl⟩ := (k _).mp u
    rw [product,product,one_mul,mul_one]
    exact ⟨rfl,rfl⟩
  · intro x u
    obtain ⟨a,rfl⟩ := (k _).mp u
    rw [inverse,product,product,inv_mul_cancel,mul_inv_cancel]
    exact ⟨rfl,rfl⟩
end IU16410.Vec
