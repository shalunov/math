import Disagreement1795

/-! Ordinary product obstruction. Both branches retain the exact
ordinary generic, the actual continuum test and the original cardinal
comparisons. This theorem has no input hypothesis about any host list. -/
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

namespace Hosts
variable (H : Hosts V) (C : ResultCode M V κ Rl)

def suitable (host e outer a : S.{u}) :=
  ∃ j ∈ segment M κ, ∃ s ∈ C.streams, C.label j s a ∧
    H.useful (segment M ℵ₀) (segment M κ) host e outer j s ∧
    ∃ src tgt π, H.Target (segment M ℵ₀) (segment M κ) host s src tgt π

def available (J f : S.{u}) :=
  ∀ h ∈ J, ∀ e, H.Basis C h e → ∀ outer ∈ segment M κ, H.basic h outer e →
    ∃ a ∈ segment M κ, H.suitable C h e outer a ∧
      ∃ j ∈ segment M κ, H.basic h j e ∧ H.allPts h fun x =>
        (H.basic h j x → pairSet (pairSet h a) x ∈ f) ∧
        (pairSet (pairSet h a) x ∈ f → H.basic h outer x)

def obstructs (J f table : S.{u}) (X : I → Type u) {n : ℕ} (p : Fin n ≃ I) :=
  ∀ h ∈ J, ∀ e, H.Basis C h e → H.Operations h e →
    ∀ outer ∈ segment M κ, ∀ a ∈ segment M κ, H.suitable C h e outer a →
      ∀ F, H.pointData (segment M ℵ₀) h (axisSet M (TaggedFace X)) F →
        H.disagreement h a f F table X M p Rl

def againstList (θ : Cardinal.{u}) (J : S.{u}) :=
  ∃ f, H.testGraph C J f ∧ H.available C J f ∧
    ∀ n : ℕ, 2 ≤ n → ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I)
      (X : I → Type u) (v : View M X κ), Fintype.card I = n ∧ Ground X κ θ ∧
      (∀ i, axisSet M (X i) ∈ base M) ∧ v.reals = Rl ∧ DomainsIn V θ v ∧
      ∀ p : Fin n ≃ I, ∃ W table, H.Miss C (orderKeys M p) v J W table ∧
        H.obstructs C J f table X p

end Hosts

structure ProductResult (M : Hull.{u}) (V : S.{u}) (κ θ : Cardinal.{u}) : Prop where
  donor : Receiver M V κ θ
  ordinary : ∃ Rl ∈ V, FullSubsets V (segment M ℵ₀) Rl ∧ SetBijection V (segment M κ) Rl ∧
    ∃ C : ResultCode M V κ Rl, ∀ H : Hosts V, ∀ J ∈ segment M (2 ^ κ), H.againstList C θ J

theorem productResult (r : Receiver M V κ θ) : ProductResult M V κ θ := by
  obtain ⟨B,hb,G,m,c⟩ := r.frame
  obtain ⟨N⟩ := clockOf r.minimum
  obtain ⟨Rl,hr,hp,bij,_,C,all⟩ := r.common
  refine ⟨r,Rl,hr,hp,bij,C,fun H J hj => ?_⟩
  have j := c.down (r.cardinals _ (by simp)) hj
  obtain ⟨f,hf,a⟩ := all H J hj
  refine ⟨f,hf,?_,fun n hn => ?_⟩
  · intro h hh e g outer ho op
    obtain ⟨b,u,s,v,t,w,lab,tst,tgt⟩ :=
      H.quotientTest C c N r.minimum.kappa (c.down j hh) g ho op
    refine ⟨t,w,⟨b,u,s,v,lab,tst,tgt⟩,b,u,tst.1,fun x hx px => ?_⟩
    simp only [H.testLookup C c hf j hh u v w lab tst.2.1 hx px]
    exact tst.2.2.2.2.2 x hx px
  obtain ⟨I,hi,nt,X,v,eq,gr,old,real,d,u⟩ := a n hn
  refine ⟨I,hi,nt,X,v,eq,gr,old,real,d,fun p => ?_⟩
  obtain ⟨W,t,b⟩ := u p
  refine ⟨W,t,b,?_⟩
  rintro h hh e g o outer _ code hk ⟨key,v₁,s,v₂,l,z,_⟩ F hF
  rw [← real]
  exact b.productDisagreement d c r.minimum.kappa j hh g o hf v₁ v₂ hk l z hF

variable {P : Type u} [Preorder P] {e : Presentation P B}

def ProductsBySets (e : Presentation P B) (κ θ : Cardinal.{u}) (b : Bool) :=
  ∀ᶠ M in club, (M.Countable → ∃ g, GenericSet M P g) ∧
    ∀ g, GenericSet M P g → Bridge e κ θ M g ∧
      (b = true → HasContinuum M (U M P g) κ ∧ SetInitial (U M P g) (segment M θ)) ∧
      (b = true ∨ HasContinuum M (U M P g) κ → ProductResult M (U M P g) κ θ)

theorem productsBySets {b : Bool} (h : ByOrdinary e κ θ b) : ProductsBySets e κ θ b := by
  unfold ProductsBySets
  unfold ByOrdinary at h
  filter_upwards [h] with M hm
  refine ⟨hm.1,fun g hg => ?_⟩
  obtain ⟨br,hc,r⟩ := hm.2 g hg
  exact ⟨br,hc,fun h' => productResult (r h')⟩

open scoped Ordinal

theorem ordinary_product_obstruction_17_9_5 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      let k := (ℵ_ ω₁ : Cardinal.{u})
      IU1794.Extension.Internal.Ordinary.CohenCase k (ℵ_ ω) ∧
        ProductsBySets (regular (Add k)) k (ℵ_ ω) true) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      let t := theta κ.ord.cof
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanCase B κ t ∧ ProductsBySets (positive B) κ t false) ∧
      IU1794.Extension.Internal.Ordinary.CohenCase κ t ∧ ProductsBySets (regular (Add κ)) κ t true) := by
  obtain ⟨jump,all⟩ := ordinary_receiver_17_9_5.{u}
  constructor
  · intro h
    obtain ⟨k,s⟩ := jump h
    exact ⟨k,productsBySets s⟩
  intro κ hk hs hc
  obtain ⟨b,k,s⟩ := all κ hk hs hc
  refine ⟨fun B _ h => ?_,k,productsBySets s⟩
  obtain ⟨a,t⟩ := b B h
  exact ⟨a,productsBySets t⟩

end IU1795.Ordinary
end
