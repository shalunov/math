import FamilyLengths1794

/-! All arities use a common real set and literal ground coordinates. The ordinal comparison, both minima and every omitted table are in the one byNames extension. -/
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

structure OrdinaryResult (V C R g K Q Θ : Obj.{u}) : Prop extends FaceConclusion V C R g K Q Θ where
  oldIncluded : V ⊆ byNames V C g
  transitive : Trans (byNames V C g)
  filter : g ∈ byNames V C g
  omega : omegaCode ∈ byNames V C g
  kappaOrdinal : K ∈ byNames V C g ∧ OrdinalDomain K
  boundOrdinal : OrdinalDomain Θ ∧ SetInitial V Θ ∧ Θ ⊆ K
  powerOrdinal : Q ∈ byNames V C g ∧ OrdinalDomain Q ∧ K ∈ Q
  common : ∃ S ∈ byNames V C g, FullSubsets (byNames V C g) omegaCode S ∧
    SetBijection (byNames V C g) K S ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (I : Type (u+1)) (_ : Fintype I) (_ : Nontrivial I) (X : I → Type (u+1)) (c : Coordinates X),
        Fintype.card I = n ∧ keys I ∈ V ∧ keys I ∈ byNames V C g ∧
        c.nodes ∈ V ∧ c.ports ∈ V ∧ c.edges ∈ V ∧
        c.nodes ∈ byNames V C g ∧ c.ports ∈ byNames V C g ∧ c.edges ∈ byNames V C g ∧
        c.axesIn V Θ ∧ c.axesIn (byNames V C g) Θ ∧ ∃ t, c.Complete V (byNames V C g) K Q S t

theorem Producer.ordinary_result (p : Producer V C R g e k)
    (s : SingularData V K M) (q : GroundPower V K Q) (un : omegaCode ∈ M)
    (b : BethOmega V M Θ) (h : FaceConclusion V C R g K Q Θ) :
    OrdinaryResult V C R g K Q Θ := by
  have old := PSet.subset_iff.mp p.old
  have d := p.context.d
  have ov := d.trans s.ground (s.ordinal.trans s.short un)
  obtain ⟨_,ot,_⟩ := b.properties d
  obtain ⟨S,hs,r,bij⟩ := h.continuum
  refine ⟨h,p.old,p.transitive,p.generic,old ov,⟨old s.ground,s.ordinal⟩,
    ⟨ot,b.initial d,PSet.subset_iff.mpr fun _ t => s.ordinal.trans h.theta t⟩,
    ⟨old q.ground,q.ordinal,q.above⟩,_,hs,r,bij,fun n hn => ?_⟩
  obtain ⟨I,l,a,X,c,e',n₁,n₂,n₃,m₁,m₂,m₃,u,v,_,t⟩ := h.arities n hn
  have hi : keys I ∈ V := d.positions ov
  exact ⟨I,l,a,X,c,e',hi,old hi,n₁,n₂,n₃,m₁,m₂,m₃,u,v,_,t.complete p hs r bij⟩

end IU1794.Extension.Internal.Ordinary.Total
end
