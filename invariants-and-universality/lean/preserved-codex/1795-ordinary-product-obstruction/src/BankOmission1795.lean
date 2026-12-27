import DecoderGraph1795

/-! The lower bound acts on the constructed graph in the very same
ordinary V. One missed output defeats all hosts and all internal
functions on tagged faces. -/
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
variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
  {J F W table : S.{u}} {L : List S.{u}}

structure DomainsIn (V : S.{u}) (θ : Cardinal.{u}) (v : View M X κ) : Prop where
  exact : Exact V θ v
  positions : axisSet M I ∈ V
  distinct : ∀ i j : I, (key M i).Equiv (key M j) → i = j
  sites : axisSet M (sites X) ∈ V
  faces : axisSet M (TaggedFace X) ∈ V
  args : v.args ∈ V
  rules : v.rules ∈ V
  outputs : v.outputs ∈ V
  assignments : v.assignments ∈ V
  catalogue : v.catalogue ∈ V

namespace Hosts
variable (H : Hosts V) (C : Coding V O K Rl)

def linked (X : I → Type u) (M : Hull.{u}) (κ : Cardinal.{u}) (F t : S.{u}) (x : Tuple X) :=
  ∀ i : I, ∃ b ∈ segment M κ, pairSet (key M (tag X x i)) b ∈ F ∧
    pairSet (key M i) b ∈ t

def spells (L : List S.{u}) (v : View M X κ) (host table F : S.{u}) :=
  ∀ x : Tuple (Axes X M), ∃ t ∈ v.args, ∃ y ∈ v.reals,
    pairSet (key M (coord X (forget X x))) y ∈ table ∧
      linked X M κ F t (forget X x) ∧ H.output C L host t y

theorem spellsIff {host f : S.{u}} (hr : v.reals = Rl)
    (g : Graph v.args Rl f (H.output C L host)) :
    H.spells C L v host table F ↔ v.Runs f table F := by
  cases hr
  constructor
  · intro a x
    obtain ⟨t,ht,y,hy,e,h,w⟩ := a x
    exact ⟨t,ht,y,hy,e,h,(g.2 _ ht _ hy).mpr w⟩
  · intro a x
    obtain ⟨t,ht,y,hy,e,h,w⟩ := a x
    exact ⟨t,ht,y,hy,e,h,(g.2 _ ht _ hy).mp w⟩

structure Miss (L : List S.{u}) (v : View M X κ) (J W table : S.{u}) : Prop where
  bank : H.Bank C L J v.args v.rules W
  listed : ∃ lists ∈ V, FullFunctions V J v.rules lists ∧ W ∈ lists
  output : table ∈ v.outputs
  graph : table ∈ V ∧ SetFunction (axisSet M (sites X)) v.reals table
  noRow : ¬v.Row J W table
  blocked : ∀ h ∈ J, ∀ F ∈ V,
    SetFunction (axisSet M (TaggedFace X)) (segment M κ) F → ¬H.spells C L v h table F

theorem omitBank (c : Frame V m) (hL : ∀ i ∈ L, i ∈ V)
    (d : DomainsIn V θ v) (hr : v.reals = Rl)
    (hq : segment M (2 ^ κ) ∈ V) (hj : J ∈ segment M (2 ^ κ)) :
    ∃ W table, H.Miss C L v J W table := by
  cases hr
  have j := c.down hq hj
  obtain ⟨W,b⟩ := H.makeBank C c hL j d.args d.rules d.exact.decoderSet
  obtain ⟨lists,hl,hl'⟩ := d.exact.lists J j
  obtain ⟨A,ha,no⟩ := (d.exact.lower J hj).2.2 W b.inside b.function
  have a := c.down d.outputs ha
  refine ⟨W,A,b,⟨lists,hl,hl',(hl' W b.inside).mpr b.function⟩,ha,
    ⟨a,(d.exact.tableSet A a).mp ha⟩,no,?_⟩
  intro h hh F hf f e
  obtain ⟨u,hu,gu⟩ := (b.function.2 _ hh).1
  exact no ⟨h,hh,u,hu,gu,F,(d.exact.labelSet _ hf).mpr f,
    (H.spellsIff C rfl (b.decoder _ hh _ hu gu)).mp e⟩

end Hosts

end IU1795.Ordinary
end
