import ActionGraphs1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Linear
open IU1795.Ordinary.Scalar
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

variable {L : Line V N X} {ops : Operations L} {R₁ : Rules c W N}
    {x₀ y₀ z₀ : Site W →₀ ℝ}

variable (D₁ : Coordinates R₁ ops U)

structure Algebra where
  zero : S.{u}
  zeroIn : zero ∈ U
  atZero : D₁.val zero = 0
  square : S.{u}
  squareIn : square ∈ V
  pairs : squareSet U square
  plus : S.{u}
  add : Action D₁ square plus (fun x y => D₁.val x + D₁.val y)
  minus : S.{u}
  sub : Action D₁ square minus (fun x y => D₁.val x - D₁.val y)
  negative : S.{u}
  negIn : negative ∈ V
  neg : SetFunction U U negative
  inverse : ∀ a b, pairSet a b ∈ negative → D₁.val b = -D₁.val a
  product : S.{u}
  productIn : product ∈ V
  rectangle : rectangle X U product
  times : S.{u}
  scale : Action D₁ product times (fun x y => L.val x • D₁.val y)

theorem algebra : Nonempty (Algebra D₁) := by
  obtain ⟨z,hz,u⟩ := D₁.realize 0 (fun _ => ⟨_,ops.zeroIn,ops.atZero⟩)
  obtain ⟨p,hp,sq⟩ := c.prod D₁.inside D₁.inside
  obtain ⟨a,ha⟩ := actionGraph D₁ ops.add false hp sq
    (fun x y => D₁.val x + D₁.val y) (fun _ _ _ => rfl)
  obtain ⟨b,hb⟩ := actionGraph D₁ ops.sub false hp sq
    (fun x y => D₁.val x - D₁.val y) (fun _ _ _ => rfl)
  obtain ⟨t,ht,r⟩ := c.prod L.inside D₁.inside
  obtain ⟨l,hl⟩ := actionGraph D₁ ops.mul true ht r
    (fun x y => L.val x • D₁.val y) (fun _ _ _ => rfl)
  have rel : Relation c (fun x y => pairSet (pairSet z x) y ∈ b) :=
    fun x y => (con c hb.1).edge ((con c (c.down D₁.inside hz)).pair x) y
  obtain ⟨g,hg,fn,h⟩ := rel.graph D₁.inside D₁.inside
    (fun _ hy => hb.2.1.2 _ ((prodPair sq).mpr ⟨hz,hy⟩))
  refine ⟨⟨z,hz,u,p,hp,sq,a,ha,b,hb,g,hg,fn,?_,t,ht,r,l,hl⟩⟩
  intro x y e
  exact (hb.2.2 _ _ _ ((h _ (typed fn e).1 _ (typed fn e).2).mp e)).trans
    (by simp only [u,zero_sub])

end IU1795.Ordinary.Linear
end
