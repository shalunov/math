import PointAction1795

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

def Action (P A₁ : S.{u}) (F : S.{u} → S.{u} → Site W →₀ ℝ) :=
  A₁ ∈ V ∧ SetFunction P U A₁ ∧
    ∀ a b d, pairSet (pairSet a b) d ∈ A₁ → D₁.val d = F a b

theorem actionGraph {F : ℝ → ℝ → ℝ} (op : Op L ops.P g F) (scalar : Bool)
    (hp : P ∈ V) (sq : rectangle (if scalar then X else U) U P)
    (f : S.{u} → S.{u} → Site W →₀ ℝ)
    (eval : ∀ x y i, f x y i = F (inVal D₁ scalar x i) (D₁.val y i)) :
    ∃ A₁, Action D₁ P A₁ f := by
  let Y := if scalar then X else U
  let r := fun (t d : S.{u}) => ∃ v ∈ Y, ∃ w ∈ U, t.Equiv (pairSet v w) ∧
    Act W X ops.zero g scalar v w d
  have hy : Y ∈ V := by
    unfold Y
    split
    · exact L.inside
    exact D₁.inside
  have rel : Relation c r := fun t d =>
    (con c hy).some ((con c D₁.inside).some ((t.wk.wk.eq ((var c).wk.pair (var c))).and
      (actD R₁.inside L.inside (c.down L.inside ops.zeroIn) op.1 scalar
        (var c).wk (var c) d.wk.wk)))
  have det (v) (hv : v ∈ Y) (w) (hw : w ∈ U) (d) (hd : d ∈ U)
      (u : r (pairSet v w) d) : D₁.val d = f v w := by
    obtain ⟨x,_,y,_,e,h⟩ := u
    obtain ⟨l,t⟩ := groundPair_inj e
    have form : Relation c (fun a b => Act W X ops.zero g scalar a b d) := fun a b =>
      actD R₁.inside L.inside (c.down L.inside ops.zeroIn) op.1 scalar a b
        (con c (c.down D₁.inside hd))
    have z := (actIff D₁ op scalar hv hw hd).mp
      ((form.congr (c.down hy hv) (c.down D₁.inside hw) l t).mpr h)
    exact Finsupp.ext fun i => (z i).trans (eval _ _ _).symm
  have maps : MapsTo P U r := by
    intro t ht
    obtain ⟨v,hv,w,hw,e⟩ := (sq _).mp ht
    have av : Available L (f v w) := by
      intro i
      obtain ⟨_,_,u,_,_,l,_,hz,z⟩ := calcAt D₁ op scalar hv hw i
      exact ⟨_,hz,by rw [eval,op.2.2 _ _ _ z,u,l]⟩
    obtain ⟨d,hd,z⟩ := D₁.realize _ av
    have eq (a) (ha : a ∈ U) (u : r t a) :=
      det _ hv _ hw _ ha ((rel.congr (c.down hp ht) (c.down D₁.inside ha) e (.refl _)).mp u)
    exact ⟨⟨_,hd,_,hv,_,hw,e,(actIff D₁ op scalar hv hw hd).mpr
      (fun i => by rw [z,eval])⟩,fun _ ha _ hb l k =>
        (D₁.same _ ha _ hb).mpr ((eq _ ha l).trans (eq _ hb k).symm)⟩
  obtain ⟨A₁,hA,fn,h⟩ := rel.graph hp D₁.inside maps
  refine ⟨_,hA,fn,fun a b d e => ?_⟩
  obtain ⟨ht,hd⟩ := typed fn e
  obtain ⟨ha,hb⟩ := (prodPair sq).mp ht
  exact det _ ha _ hb _ hd ((h _ ht _ hd).mp e)

end IU1795.Ordinary.Linear
end
