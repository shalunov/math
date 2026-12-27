import LabelBits1795

/-! A list is coded by relations for the carriers, units, products and
an indexed basis. No host-to-decoder map or test family is input.
All basis indices are ordinals below the same K. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}
variable {O K Rl : S.{u}}
variable {h a b t s i j w r : A → S.{u}} 

structure Hosts (V : S.{u}) where
  pool : S.{u}
  rows : S.{u}
  units : S.{u}
  products : S.{u}
  basis : S.{u}
  poolIn : pool ∈ V
  rowsIn : rows ∈ V
  unitsIn : units ∈ V
  productsIn : products ∈ V
  basisIn : basis ∈ V

namespace Hosts
variable (H : Hosts V) (C : Coding V O K Rl)

def pt (h x : S.{u}) := pairSet h x ∈ H.rows
def one (h x : S.{u}) := pairSet h x ∈ H.units
def mul (h x y z : S.{u}) := pairSet (pairSet h x) (pairSet y z) ∈ H.products
def basic (h b x : S.{u}) := pairSet (pairSet h b) x ∈ H.basis
def near (h b x y : S.{u}) :=
  ∃ z ∈ H.pool, H.pt h z ∧ H.basic h b z ∧ H.mul h x z y

theorem ptD (u : T c R h) (v : T c R x) : D c R (fun w => H.pt (h w) (x w)) :=
  (con c H.rowsIn).edge u v
theorem oneD (u : T c R h) (v : T c R x) : D c R (fun w => H.one (h w) (x w)) :=
  (con c H.unitsIn).edge u v
theorem mulD (u : T c R h) (v : T c R x) (p : T c R y) (q : T c R z) :
    D c R (fun w => H.mul (h w) (x w) (y w) (z w)) :=
  (con c H.productsIn).edge (u.pair v) (p.pair q)
theorem basicD (u : T c R h) (v : T c R b) (p : T c R x) :
    D c R (fun w => H.basic (h w) (b w) (x w)) :=
  (con c H.basisIn).edge (u.pair v) p
theorem nearD (u : T c R h) (v : T c R b) (p : T c R x) (q : T c R y) :
    D c R (fun w => H.near (h w) (b w) (x w) (y w)) :=
  (con c H.poolIn).some ((H.ptD u.wk (var c)).and ((H.basicD u.wk v.wk (var c)).and
    (H.mulD u.wk p.wk (var c) q.wk)))


/-- The sequence s specifies basic identity neighborhoods. For a
separating sequence or a normal subgroup sequence this is equality
in the target quotient. -/
def close (O K h s x y : S.{u}) :=
  ∀ i ∈ O, ∃ b ∈ K, pairSet i b ∈ s ∧ H.near h b x y

def test (O K h j s : S.{u}) :=
  ∃ x ∈ H.pool, H.pt h x ∧ H.one h x ∧ H.basic h j x ∧ H.close O K h s x x

def accepts (O K h j s x : S.{u}) :=
  ∃ y ∈ H.pool, H.pt h y ∧ H.basic h j y ∧ H.close O K h s y x

def pick (K h s x i b : S.{u}) :=
  H.basic h b x ∧ ∃ j ∈ K, pairSet i j ∈ s ∧
    ∀ y ∈ H.pool, H.pt h y → H.basic h b y → H.near h j x y

def approx (O K h s x t : S.{u}) :=
  ∀ i ∈ O, ∃ b ∈ K, pairSet i b ∈ t ∧ H.pick K h s x i b

def represents (h s x a l : S.{u}) :=
  H.pt h x ∧ ∃ t ∈ C.streams, H.approx O K h s x t ∧ C.label a t l

include C
theorem closeD (u : T c R h) (v : T c R s) (p : T c R x) (q : T c R y) :
    D c R (fun w => H.close O K (h w) (s w) (x w) (y w)) :=
  (con c C.omega).all ((con c C.kappa).some
    ((v.wk.wk.edge (var c).wk (var c)).and (H.nearD u.wk.wk (var c) p.wk.wk q.wk.wk)))

theorem testD (u : T c R h) (v : T c R j) (p : T c R s) :
    D c R (fun w => H.test O K (h w) (j w) (s w)) :=
  (con c H.poolIn).some ((H.ptD u.wk (var c)).and ((H.oneD u.wk (var c)).and
    ((H.basicD u.wk v.wk (var c)).and (H.closeD C u.wk p.wk (var c) (var c)))))

theorem acceptsD (u : T c R h) (v : T c R j) (p : T c R s) (q : T c R x) :
    D c R (fun w => H.accepts O K (h w) (j w) (s w) (x w)) :=
  (con c H.poolIn).some ((H.ptD u.wk (var c)).and ((H.basicD u.wk v.wk (var c)).and
    (H.closeD C u.wk p.wk (var c) q.wk)))

theorem pickD (u : T c R h) (v : T c R s) (p : T c R x) (q : T c R i) (d : T c R b) :
    D c R (fun w => H.pick K (h w) (s w) (x w) (i w) (b w)) :=
  (H.basicD u d p).and ((con c C.kappa).some ((v.wk.edge q.wk (var c)).and
    ((con c H.poolIn).all ((H.ptD u.wk.wk (var c)).imp
      ((H.basicD u.wk.wk d.wk.wk (var c)).imp
        (H.nearD u.wk.wk (var c).wk p.wk.wk (var c)))))))

theorem approxD (u : T c R h) (v : T c R s) (p : T c R x) (q : T c R t) :
    D c R (fun w => H.approx O K (h w) (s w) (x w) (t w)) :=
  (con c C.omega).all ((con c C.kappa).some
    ((q.wk.wk.edge (var c).wk (var c)).and
      (H.pickD C u.wk.wk v.wk.wk p.wk.wk (var c).wk (var c))))

theorem representsD (u : T c R h) (v : T c R s) (p : T c R x) (q : T c R a) (d : T c R b) :
    D c R (fun w => H.represents C (h w) (s w) (x w) (a w) (b w)) :=
  (H.ptD u p).and ((con c C.streamsIn).some
    ((H.approxD C u.wk v.wk p.wk (var c)).and (C.labelD q.wk (var c) d.wk)))

end Hosts

end IU1795.Ordinary
end
