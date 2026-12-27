import FieldInverses1795
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Scalar
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ Z₀ δ₀ : S.{u}}

variable (L : Line V N X)

theorem ratGraph (c : Frame V m) (q : RationalOrder V N Q) :
    ∃ g ∈ V, SetFunction O X g ∧ ∀ a : ℚ, ∀ d, pairSet (rat N a) d ∈ g → L.val d = a := by
  let r (i d : S.{u}) := ∀ j ∈ O, j ∈ d ↔ pairSet j i ∈ Q
  have rel : Relation c r := fun i d =>
    (con c L.omega).all (((var c).mem d.wk).bi ((con c q.graph).edge (var c) i.wk))
  have read (i d) (hd : d ∈ X) (a : ℚ) (u : i.Equiv (rat N a)) :
      r i d ↔ L.val d = a := by
    constructor
    · intro h
      exact (L.reads _ hd).unique ⟨(L.reads _ hd).1,fun b => (h _ (ratIn N b)).trans
        ((q.read _ _ b a (.refl _) u).trans Rat.cast_lt.symm)⟩
    intro h j hj
    obtain ⟨b,v⟩ := enumRat N hj
    rw [(L.reads _ hd).atRat v,h,Rat.cast_lt,q.read _ _ b a v u]
  have maps : MapsTo O X r := by
    intro i hi
    obtain ⟨a,u⟩ := enumRat N hi
    obtain ⟨x,hx,e⟩ := rational L q c a
    exact ⟨⟨_,hx,(read _ _ hx _ u).mpr e⟩,fun _ l _ b s w =>
      (L.eq l b).mpr (((read _ _ l _ u).mp s).trans ((read _ _ b _ u).mp w).symm)⟩
  obtain ⟨g,hg,fn,h⟩ := rel.graph L.omega L.inside maps
  exact ⟨_,hg,fn,fun a d u => (read _ _ (typed fn u).2 a (.refl _)).mp
    ((h _ (ratIn N a) _ (typed fn u).2).mp u)⟩

def powPositive (x y : ℝ) := |x| ^ max 1 y

theorem continuousPower : Continuous (fun z : ℝ × ℝ => powPositive z.1 z.2) :=
  continuous_fst.abs.rpow (continuous_const.max continuous_snd)
    (fun _ => .inr (one_pos.trans_le (le_max_left _ _)))

structure Operations where
  P : S.{u}
  square : P ∈ V
  pairs : squareSet X P
  zero : S.{u}
  zeroIn : zero ∈ X
  atZero : L.val zero = 0
  one : S.{u}
  oneIn : one ∈ X
  atOne : L.val one = 1
  order : S.{u}
  lt : Ordered L order
  complete : OrderComplete L
  rational : S.{u}
  rationalIn : rational ∈ V
  fn : SetFunction O X rational
  atRat : ∀ a : ℚ, ∀ d, pairSet (rat N a) d ∈ rational → L.val d = a
  plus : S.{u}
  add : Op L P plus (· + ·)
  minus : S.{u}
  sub : Op L P minus (· - ·)
  times : S.{u}
  mul : Op L P times (· * ·)
  negative : S.{u}
  neg : Unary L negative Neg.neg
  reciprocal : S.{u}
  inv : Unary L reciprocal (·⁻¹)
  powers : S.{u}
  pow : Op L P powers powPositive

theorem exponent (ops : Operations L) (x y t : S.{u}) (h : pairSet (pairSet x y) t ∈ ops.powers)
    (pos : 0 ≤ L.val x) (p : 1 ≤ L.val y) : L.val t = L.val x ^ L.val y := by
  rw [ops.pow.2.2 _ _ _ h,powPositive,abs_of_nonneg pos,max_eq_right p]

end IU1795.Ordinary.Scalar
end
