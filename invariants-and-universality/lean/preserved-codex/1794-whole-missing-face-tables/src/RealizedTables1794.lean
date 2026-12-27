import FamilyNumber1794

/-! An ordinary table minimum on the actual old coordinates for each arity, stated both by ordinal lengths and by the internal size of subfamilies. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
open IU1632
variable {Θ : Obj.{u}}

structure Realized (V C R g K Q Θ : Obj.{u}) : Prop extends OrdinaryResult V C R g K Q Θ where
  numbers : ∃ S ∈ byNames V C g, FullSubsets (byNames V C g) omegaCode S ∧
    SetBijection (byNames V C g) K S ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (I : Type (u+1)) (_ : Fintype I) (_ : Nontrivial I) (X : I → Type (u+1)) (c : Coordinates X),
        Fintype.card I = n ∧ keys I ∈ V ∧ keys I ∈ byNames V C g ∧
        c.nodes ∈ V ∧ c.ports ∈ V ∧ c.edges ∈ V ∧
        c.nodes ∈ byNames V C g ∧ c.ports ∈ byNames V C g ∧ c.edges ∈ byNames V C g ∧
        c.axesIn V Θ ∧ c.axesIn (byNames V C g) Θ ∧
        ∃ t, c.Complete V (byNames V C g) K Q S t ∧ c.Number t (byNames V C g) K Q

theorem Producer.realize (p : Producer V C R g e k)
    (ho : omegaCode ∈ V) (hq : Q ∈ V) (h : OrdinaryResult V C R g K Q Θ) :
    Realized V C R g K Q Θ := by
  obtain ⟨_,hs,s,b,u⟩ := h.common
  refine ⟨h,_,hs,s,b,fun n hn => ?_⟩
  obtain ⟨I,l,i,X,c,q,v,w,n₁,n₂,n₃,m₁,m₂,m₃,a,f,_,t⟩ := u n hn
  exact ⟨I,l,i,X,c,q,v,w,n₁,n₂,n₃,m₁,m₂,m₃,a,f,_,t,t.1.number p ho n₁ hq⟩

theorem CohenAt.realize (d : Ground V) (coll : Collection V)
    (hk : K ∈ V) (ho : omegaCode ∈ K) (hq : Q ∈ V)
    {Z : Obj.{u} → Obj.{u} → Obj.{u} → Prop}
    (h : CohenAt V K (fun C R g => OrdinaryResult V C R g K Q Θ ∧ Z C R g)) :
    CohenAt V K (fun C R g => Realized V C R g K Q Θ ∧ Z C R g) := by
  apply d.cohen_at hk ho
  intro κ v w key C R H g hc hr o gen bits
  have l : Context V C R g (regular (Add κ)) key := ⟨d,hc,hr,o,cohen_reflects κ,gen⟩
  obtain ⟨a,b⟩ := h.1 _ _ _ _ _ _ _ _ hc hr o gen bits
  exact ⟨(l.producer coll denseRegular).realize (d.trans hk ho) hq a,b⟩

end IU1794.Extension.Internal.Ordinary.Total
end
