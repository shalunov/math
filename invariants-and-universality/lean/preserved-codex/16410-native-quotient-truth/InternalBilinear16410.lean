import InternalOmittedGraph16410

/-! Same-model algebra needed for the printed Heisenberg guest. Its
bilinear input is one true internal map, not an external function or
a pre-existing group construction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000

namespace IU16410.CentralPool.Heisenberg
open ZFCModel
open SINMetric (product_mem inverse_mem inverse_product)
variable {M : ZFCModel.{0}}

def Abelian (G : GroupCode M) : Prop :=
  ∀ x y, M.mem x G.carrier → M.mem y G.carrier → G.prod x y = G.prod y x

def eval (f a b : M.obj) : M.obj := M.app f (M.ordered a b)

structure Bilinear (A B Z : GroupCode M) (f : M.obj) : Prop where
  code : ∃ P, M.Product A.carrier B.carrier P ∧ M.Map f P Z.carrier
  left : ∀ x y z, M.mem x A.carrier → M.mem y A.carrier → M.mem z B.carrier →
    eval f (A.prod x y) z = Z.prod (eval f x z) (eval f y z)
  right : ∀ x y z, M.mem x A.carrier → M.mem y B.carrier → M.mem z B.carrier →
    eval f x (B.prod y z) = Z.prod (eval f x y) (eval f x z)

theorem assoc (G : GroupCode M) {x y z : M.obj}
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (hz : M.mem z G.carrier) :
    G.prod (G.prod x y) z = G.prod x (G.prod y z) := G.assoc _ _ _ hx hy hz

theorem unitL (G : GroupCode M) {x : M.obj} (hx : M.mem x G.carrier) :
    G.prod G.id x = x := (G.unit_law x hx).1

theorem unitR (G : GroupCode M) {x : M.obj} (hx : M.mem x G.carrier) :
    G.prod x G.id = x := (G.unit_law x hx).2

theorem invL (G : GroupCode M) {x : M.obj} (hx : M.mem x G.carrier) :
    G.prod (G.inverse x) x = G.id := (G.inv_law x hx).1

theorem invR (G : GroupCode M) {x : M.obj} (hx : M.mem x G.carrier) :
    G.prod x (G.inverse x) = G.id := (G.inv_law x hx).2

theorem inverse_unique (G : GroupCode M) {x y : M.obj}
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (xy : G.prod y x = G.id) :
    y = G.inverse x := by
  calc
    y = G.prod y G.id := (unitR G hy).symm
    _ = G.prod y (G.prod x (G.inverse x)) := congrArg (G.prod y) (invR G hx).symm
    _ = G.prod (G.prod y x) (G.inverse x) := (assoc G hy hx (inverse_mem G hx)).symm
    _ = G.prod G.id (G.inverse x) := congrArg (fun s => G.prod s (G.inverse x)) xy
    _ = G.inverse x := unitL G (inverse_mem G hx)

theorem idempotent_unit (G : GroupCode M) {x : M.obj} (hx : M.mem x G.carrier)
    (e : G.prod x x = x) : x = G.id := by
  calc
    x = G.prod G.id x := (unitL G hx).symm
    _ = G.prod (G.prod (G.inverse x) x) x := congrArg (fun s => G.prod s x) (invL G hx).symm
    _ = G.prod (G.inverse x) (G.prod x x) := assoc G (inverse_mem G hx) hx hx
    _ = G.prod (G.inverse x) x := congrArg (G.prod (G.inverse x)) e
    _ = G.id := invL G hx

theorem eval_mem {A B Z : GroupCode M} {f x y : M.obj} (F : Bilinear A B Z f)
    (hx : M.mem x A.carrier) (hy : M.mem y B.carrier) : M.mem (eval f x y) Z.carrier := by
  obtain ⟨P,hP,hm⟩ := F.code
  exact (hm.2 _ ((hP _).mpr ⟨x,y,hx,hy,rfl⟩)).1

theorem eval_left_unit {A B Z : GroupCode M} {f y : M.obj} (F : Bilinear A B Z f)
    (hy : M.mem y B.carrier) : eval f A.id y = Z.id := by
  have h := F.left _ _ _ A.unit_mem A.unit_mem hy
  rw [unitL A A.unit_mem] at h
  exact idempotent_unit Z (eval_mem F A.unit_mem hy) h.symm

theorem eval_right_unit {A B Z : GroupCode M} {f x : M.obj} (F : Bilinear A B Z f)
    (hx : M.mem x A.carrier) : eval f x B.id = Z.id := by
  have h := F.right _ _ _ hx B.unit_mem B.unit_mem
  rw [unitL B B.unit_mem] at h
  exact idempotent_unit Z (eval_mem F hx B.unit_mem) h.symm

theorem eval_left_inverse {A B Z : GroupCode M} {f x y : M.obj} (F : Bilinear A B Z f)
    (hx : M.mem x A.carrier) (hy : M.mem y B.carrier) :
    eval f (A.inverse x) y = Z.inverse (eval f x y) := by
  apply inverse_unique Z (eval_mem F hx hy) (eval_mem F (inverse_mem A hx) hy)
  have h := F.left (A.inverse x) x y (inverse_mem A hx) hx hy
  rw [invL A hx,eval_left_unit F hy] at h
  exact h.symm

theorem eval_right_inverse {A B Z : GroupCode M} {f x y : M.obj} (F : Bilinear A B Z f)
    (hx : M.mem x A.carrier) (hy : M.mem y B.carrier) :
    eval f x (B.inverse y) = Z.inverse (eval f x y) := by
  apply inverse_unique Z (eval_mem F hx hy) (eval_mem F hx (inverse_mem B hy))
  have h := F.right x (B.inverse y) y hx (inverse_mem B hy) hy
  rw [invL B hy,eval_right_unit F hx] at h
  exact h.symm

theorem center_swap (Z : GroupCode M) (comm : Abelian Z) {a b c : M.obj}
    (ha : M.mem a Z.carrier) (hb : M.mem b Z.carrier) (hc : M.mem c Z.carrier) :
    Z.prod (Z.prod a b) c = Z.prod (Z.prod a c) b := by
  exact (assoc Z ha hb hc).trans ((congrArg (Z.prod a) (comm b c hb hc)).trans (assoc Z ha hc hb).symm)

theorem center_assoc6 (Z : GroupCode M) (comm : Abelian Z) {a b c u v w : M.obj}
    (ha : M.mem a Z.carrier) (hb : M.mem b Z.carrier) (hc : M.mem c Z.carrier)
    (hu : M.mem u Z.carrier) (hv : M.mem v Z.carrier) (hw : M.mem w Z.carrier) :
    Z.prod (Z.prod (Z.prod (Z.prod a b) u) c) (Z.prod v w) =
      Z.prod (Z.prod a (Z.prod (Z.prod b c) w)) (Z.prod u v) := by
  let P := Z.prod (Z.prod a b) c
  have ab := product_mem Z ha hb
  have Pm : M.mem P Z.carrier := product_mem Z ab hc
  have h0 := center_swap Z comm ab hu hc
  have h1 := (assoc Z (product_mem Z Pm hu) hv hw).symm
  have h2 := assoc Z Pm hu hv
  have h3 := center_swap Z comm Pm (product_mem Z hu hv) hw
  have h4 : Z.prod P w = Z.prod a (Z.prod (Z.prod b c) w) := by
    unfold P
    rw [assoc Z ha hb hc,assoc Z ha (product_mem Z hb hc) hw]
  exact (congrArg (fun x => Z.prod x (Z.prod v w)) h0).trans
    (h1.trans ((congrArg (fun x => Z.prod x w) h2).trans
      (h3.trans (congrArg (fun x => Z.prod x (Z.prod u v)) h4))))

end IU16410.CentralPool.Heisenberg

#print axioms IU16410.CentralPool.Heisenberg.eval_left_inverse
#print axioms IU16410.CentralPool.Heisenberg.eval_right_inverse
#print axioms IU16410.CentralPool.Heisenberg.center_assoc6
