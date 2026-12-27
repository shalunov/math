import AlephIdentification1794

/-! The cardinal comparison also holds against every internally small subfamily, including the empty family and partial enumerations. -/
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
variable {I : Type (u+1)} {X : I → Type (u+1)} {s₀ : Spaces.{u}}
variable {l₀ : Coordinates X}
variable {U L : Obj.{u}}

def Coordinates.Covers (c : Coordinates X) (s : Spaces.{u}) (K L : Obj.{u}) :=
  ∀ A ∈ s.outputs, ∃ D ∈ L, ∃ F ∈ s.assignments, c.Runs s K D A F

def Coordinates.Number (c : Coordinates X) (s : Spaces.{u}) (U K Q : Obj.{u}) :=
  s.rules ∈ s.catalogue ∧ SetAtMost U s.rules Q ∧ c.Covers s K s.rules ∧
  ∀ J ∈ Q, ∀ L ∈ s.catalogue, SetAtMost U L J →
    ∃ A ∈ s.outputs, ∀ D ∈ L, ∀ F ∈ s.assignments, ¬c.Runs s K D A F

theorem Coordinates.Exact.number (p : Producer V C R g e k)
    (h : l₀.Exact V (byNames V C g) K Q s₀)
    (ho : omegaCode ∈ V) (hx : l₀.nodes ∈ V) (hq : Q ∈ V) :
    l₀.Number s₀ (byNames V C g) K Q := by
  have dom := h.domain
  have old := PSet.subset_iff.mp p.old
  have d := p.context.d
  obtain ⟨_,hw,fn,sur,_,hf,_,all⟩ := h.full
  refine ⟨(dom.families _ dom.rules).mpr (PSet.subset_iff.mpr fun _ t => t),
    ⟨_,hw,fun _ t => (fn.2 _ t).2,sur⟩,fun _ t => ?_,fun J hj L hl le => ?_⟩
  · obtain ⟨_,_,_,hd,_,r⟩ := all _ t
    exact ⟨_,hd,_,hf,r⟩
  · by_cases ex : ∃ D, D ∈ L
    · obtain ⟨_,hd⟩ := ex
      have lv := p.transitive dom.catalogue hl
      obtain ⟨_,ht,u,v⟩ := p.context.total_cover lv (old (d.trans hq hj)) hd le
      have sub := (dom.families _ lv).mp hl
      obtain ⟨_,ha,n⟩ := h.miss _ hj _ ht (widen sub u)
      refine ⟨_,ha,fun _ r _ a z => ?_⟩
      obtain ⟨_,hi,w⟩ := v _ r
      exact n ⟨_,hi,_,PSet.subset_iff.mp sub r,w,_,a,z⟩
    · have real := (dom.subsets _ (old ho)).mpr (PSet.subset_iff.mpr fun _ t => t)
      obtain ⟨_,ha,u,_⟩ := d.constant_graph hx ho real
      exact ⟨_,(dom.tableSet _ (old ha)).mpr u,fun _ hd => (ex ⟨_,hd⟩).elim⟩

end IU1794.Extension.Internal.Ordinary.Total
end
