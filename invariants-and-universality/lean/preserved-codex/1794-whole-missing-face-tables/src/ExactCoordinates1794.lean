import InternalAxes1794

/-! The internal decoder set is enumerated by one covering array. Every shorter array misses an actual table. Both assertions also apply to ordinal enumerations of families. -/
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
variable {Θ : Obj.{u}}

structure Coordinates.Exact (c : Coordinates X) (V U K Q : Obj.{u}) (s : Spaces.{u}) : Prop where
  domain : FullSpaces U omegaCode K (keys I) c.nodes c.ports s
  full : ∃ W ∈ U, SetFunction Q s.rules W ∧ (∀ D ∈ s.rules, ∃ i ∈ Q, pairSet i D ∈ W) ∧
      ∃ F ∈ s.assignments, F ∈ V ∧ ∀ A ∈ s.outputs,
        ∃ i ∈ Q, ∃ D ∈ s.rules, pairSet i D ∈ W ∧ c.Runs s K D A F
  cover : c.Arrays s K U Q
  family : c.Families s K U Q
  strict : ∀ J ∈ Q, ¬c.Arrays s K U J
  strictFamilies : ∀ J ∈ Q, ¬c.Families s K U J
  miss : ∀ J ∈ Q, ∀ W ∈ U, SetFunction J s.rules W → ∃ a ∈ s.outputs, ¬c.Row s K J W a

theorem Producer.coded_exact [Nontrivial I] [Finite I] (p : Producer V C R g e k)
    (s : SingularData V K M) (q : GroundPower V K Q) (cf : ∀ y ∈ M, ¬Cofinal V y K)
    (count : PartitionCount V C R K) (cont : RealSize (byNames V C g) omegaCode K)
    (ho : omegaCode ∈ K) (bound : Θ ∈ K) (u : Weighted V M Θ l₀) :
    ∃ t, l₀.Exact V (byNames V C g) K Q t := by
  have d := p.context.d
  have hi : keys I ∈ V := d.positions (d.trans s.ground ho)
  obtain ⟨t,dom⟩ := p.context.spaces p.collection (d.trans s.ground ho) s.ground hi u.nodes u.ports
  obtain ⟨_,hw,w,r⟩ := u.height
  obtain ⟨full,cov⟩ := p.coded_cover (l₀ := l₀) s q (p.preserved_power s q count).size ho hi
    u.ports u.nodes u.edges (u.face_size d s ho bound) dom
  have m (J) (h : J ∈ Q) (A) (a : A ∈ byNames V C g) :=
    p.coded_miss (l₀ := l₀) s q cf count cont ho hi u.ports u.nodes u.edges hw w r dom h a
  have strict (J) (h : J ∈ Q) : ¬l₀.Arrays t K (byNames V C g) J := by
    rintro ⟨_,ha,fn,z⟩
    obtain ⟨_,hb,n⟩ := m _ h _ ha fn
    exact n (z _ hb)
  refine ⟨_,dom,full,cov,?_,strict,?_,m⟩
  · obtain ⟨W,hW,fn,sur,_,hf,_,test⟩ := full
    refine ⟨_,(dom.families _ dom.rules).mpr (PSet.subset_iff.mpr fun _ h => h),
      _,hW,fn,sur,fun _ ha => ?_⟩
    obtain ⟨_,_,_,hd,_,e'⟩ := test _ ha
    exact ⟨_,hd,_,hf,e'⟩
  · rintro J h ⟨_,hs,_,ha,fn,sur,runs⟩
    have sub := (dom.families _ (trans_extension d.trans dom.catalogue hs)).mp hs
    refine strict _ h ⟨_,ha,widen sub fn,fun _ hb => ?_⟩
    obtain ⟨D,hd,f⟩ := runs _ hb
    obtain ⟨_,ij,v⟩ := sur D hd
    exact ⟨_,ij,_,PSet.subset_iff.mp sub hd,v,f⟩

end IU1794.Extension.Internal.Ordinary.Total
end
