import CodedArguments1794

/-! A covering array on internal ordered pairs, with the same complete rule set and one fixed assignment. -/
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
theorem Producer.coded_cover [Nontrivial I] [Finite I] (p : Producer V C R g e k)
    (s : SingularData V K M) (q : GroundPower V K Q) (hc : SetAtMost V C K)
    (ho : omegaCode ∈ K) (hi : keys I ∈ V) (ht : l₀.ports ∈ V)
    (hx : l₀.nodes ∈ V) (edge : l₀.edges ∈ V)
    (small : SetAtMost V l₀.ports K)
    (domain : FullSpaces (byNames V C g) omegaCode K (keys I) l₀.nodes l₀.ports s₀) :
    (∃ W ∈ byNames V C g, SetFunction Q s₀.rules W ∧
      (∀ D ∈ s₀.rules, ∃ i ∈ Q, pairSet i D ∈ W) ∧
      ∃ F ∈ s₀.assignments, F ∈ V ∧ ∀ A ∈ s₀.outputs,
        ∃ i ∈ Q, ∃ D ∈ s₀.rules, pairSet i D ∈ W ∧ l₀.Runs s₀ K D A F) ∧
    l₀.Arrays s₀ K (byNames V C g) Q := by
  have l := p.context
  have old := PSet.subset_iff.mp p.old
  have f := domain
  obtain ⟨ha,args,_,bound⟩ := p.decoder_bound s q hc ho hi f
  have ov := l.d.trans s.ground ho
  have real := (f.subsets _ (old ov)).mpr (PSet.subset_iff.mpr fun _ h => h)
  obtain ⟨_,hd,u,_⟩ := l.d.constant_graph ha ov real
  obtain ⟨W,hw,fn,sur⟩ := l.total_cover f.rules (old q.ground)
    ((f.decoderSet _ (old hd)).mpr u) bound
  obtain ⟨F,hf,lab,H,hh,m,r⟩ := l.d.coded_arguments hi ht hx edge s.ground s.ordinal small ha args
  have f₀ := (f.labelSet _ (old hf)).mpr lab
  have runs (A) (hA : A ∈ s₀.outputs) :
      ∃ i ∈ Q, ∃ D ∈ s₀.rules, pairSet i D ∈ W ∧ l₀.Runs s₀ K D A F := by
    have av := p.transitive f.outputs hA
    have table := (f.tableSet _ av).mp hA
    obtain ⟨D,hD,t,b⟩ := l.lookup_rule f.args f.reals (old hx) (old hh) av real m table
    have rule := (f.decoderSet _ hD).mpr t
    obtain ⟨_,hj,a⟩ := sur _ rule
    refine ⟨_,hj,_,rule,a,fun x => ?_⟩
    have xs := l₀.node.inside x
    obtain ⟨_,ht',c,g⟩ := r x
    obtain ⟨_,hy,y⟩ := (table.2 _ xs).1
    exact ⟨_,ht',_,hy,y,g,b _ ht' _ xs c _ hy y⟩
  have arr : l₀.Arrays s₀ K (byNames V C g) Q := by
    refine ⟨_,hw,fn,fun A hA => ?_⟩
    obtain ⟨_,hj,_,hd,t,m⟩ := runs A hA
    exact ⟨_,hj,_,hd,t,_,f₀,m⟩
  exact ⟨⟨_,hw,fn,sur,_,f₀,hf,runs⟩,arr⟩



end IU1794.Extension.Internal.Ordinary.Total
end
