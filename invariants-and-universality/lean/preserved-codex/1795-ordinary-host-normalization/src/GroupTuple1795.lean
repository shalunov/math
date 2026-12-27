import OrdinaryProduct1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Normalize
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Rl J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}

/-- All seven entries of a row are ordinary sets. -/
structure Row where
  X : S.{u}
  e : S.{u}
  mul : S.{u}
  inv : S.{u}
  opens : S.{u}
  idx : S.{u}
  base : S.{u}

def Row.code (d : Row.{u}) :=
  pairSet (pairSet d.X d.e) (pairSet (pairSet d.mul d.inv)
    (pairSet d.opens (pairSet d.idx d.base)))

def sub (a b : S.{u}) := ∀ x ∈ a, x ∈ b

def squareSet (a p : S.{u}) :=
  ∀ t, t ∈ p ↔ ∃ x ∈ a, ∃ y ∈ a, t.Equiv (pairSet x y)

theorem typed {a b f i j : S.{u}} (fn : SetFunction a b f)
    (h : pairSet i j ∈ f) : i ∈ a ∧ j ∈ b := by
  obtain ⟨x,hx,y,hy,e⟩ := fn.1 _ h
  obtain ⟨p,q⟩ := groundPair_inj e
  exact ⟨(PSet.Mem.congr_left p).mpr hx,(PSet.Mem.congr_left q).mpr hy⟩

theorem unique {a b f i j k : S.{u}} (fn : SetFunction a b f)
    (h : pairSet i j ∈ f) (g : pairSet i k ∈ f) : j.Equiv k :=
  (fn.2 _ (typed fn h).1).2 _ (typed fn h).2 _ (typed fn g).2 h g

namespace Row
variable (d : Row.{u})

def times (x y z : S.{u}) := pairSet (pairSet x y) z ∈ d.mul
def inverses (x y : S.{u}) := pairSet x y ∈ d.inv
def atIndex (i x : S.{u}) := ∃ U ∈ d.opens, pairSet i U ∈ d.base ∧ x ∈ U

structure Laws (V K : S.{u}) : Prop where
  carrier : d.X ∈ V
  unit : d.e ∈ d.X
  product : d.mul ∈ V
  inverse : d.inv ∈ V
  topology : d.opens ∈ V
  indices : d.idx ∈ V
  basis : d.base ∈ V
  binary : ∃ p ∈ V, squareSet d.X p ∧ SetFunction p d.X d.mul
  unary : SetFunction d.X d.X d.inv
  left : ∀ x ∈ d.X, d.times d.e x x
  right : ∀ x ∈ d.X, d.times x d.e x
  invLaw : ∀ {x y}, d.inverses x y → d.times x y d.e ∧ d.times y x d.e
  assoc : ∀ {x y z a b w}, d.times x y a → d.times y z b →
    (d.times a z w ↔ d.times x b w)
  bounded : sub d.idx K
  initial : ∀ i ∈ d.idx, sub i d.idx
  indexed : SetFunction d.idx d.opens d.base
  subsets : ∀ U ∈ d.opens, sub U d.X
  top : d.X ∈ d.opens
  empty : ∃ U ∈ d.opens, ∀ x, x ∉ U
  inter : ∀ {P Q}, P ∈ d.opens → Q ∈ d.opens →
    ∃ U ∈ d.opens, ∀ x, x ∈ U ↔ x ∈ P ∧ x ∈ Q
  unions : ∀ F ∈ V, sub F d.opens →
    ∃ U ∈ d.opens, ∀ x, x ∈ U ↔ ∃ P ∈ F, x ∈ P
  hausdorff : ∀ {x y}, x ∈ d.X → y ∈ d.X → ¬ x.Equiv y →
    ∃ P ∈ d.opens, ∃ Q ∈ d.opens, x ∈ P ∧ y ∈ Q ∧ ∀ z ∈ P, z ∉ Q
  continuous : ∀ {x y z U}, d.times x y z → U ∈ d.opens → z ∈ U →
    ∃ P ∈ d.opens, ∃ Q ∈ d.opens, x ∈ P ∧ y ∈ Q ∧
      ∀ a ∈ P, ∀ b ∈ Q, ∀ t, d.times a b t → t ∈ U
  inversion : ∀ {x y U}, d.inverses x y → U ∈ d.opens → y ∈ U →
    ∃ P ∈ d.opens, x ∈ P ∧ ∀ a ∈ P, ∀ b, d.inverses a b → b ∈ U
  globalBase : ∀ U ∈ d.opens, ∀ x ∈ U, ∃ i ∈ d.idx,
    ∃ P ∈ d.opens, pairSet i P ∈ d.base ∧ x ∈ P ∧ sub P U

end Row

/-- L itself is the indexed function. Y bounds the carriers, not the set of translates. -/
structure Listed (V K J L W Y : S.{u}) : Prop where
  domain : J ∈ V
  codes : W ∈ V
  graph : L ∈ V
  bound : Y ∈ V
  fn : SetFunction J W L
  rows : ∀ h ∈ J, ∃ d : Row, pairSet h d.code ∈ L ∧ d.Laws V K ∧ sub d.X Y

end IU1795.Ordinary.Normalize
end
