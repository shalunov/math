import LookupRule1794

/-! A set graph at Q listing all real-valued rules. For each table the same old injective face assignment suffices. -/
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
variable {I : Type (u+1)} [Nontrivial I] {X : I → Type (u+1)} {s₀ : Spaces.{u}}

theorem Ground.constant_graph (d : Ground V) (ha : a ∈ V) (hb : b ∈ V)
    (h : b ∈ S) : ∃ F ∈ V, SetFunction a S F ∧ ∀ x ∈ a, pairSet x b ∈ F := by
  obtain ⟨F,hf,m⟩ := d.product ha (d.single hb)
  have r (x) (hx : x ∈ a) := (m _).mpr ⟨_,hx,_,PSet.mem_singleton.mpr (.refl b),.refl _⟩
  have out (x y) (u : pairSet x y ∈ F) : y.Equiv b := by
    obtain ⟨_,_,_,hy,eq⟩ := (m _).mp u
    exact (groundPair_inj eq).2.trans (PSet.mem_singleton.mp hy)
  refine ⟨_,hf,⟨?_,fun _ hx => ⟨⟨_,h,r _ hx⟩,
    fun _ _ _ _ i j => (out _ _ i).trans (out _ _ j).symm⟩⟩,r⟩
  intro _ u
  obtain ⟨_,hx,_,hy,e⟩ := (m _).mp u
  exact ⟨_,hx,_,(PSet.Mem.congr_left (PSet.mem_singleton.mp hy)).mpr h,e⟩

theorem Producer.cover [Finite I] (p : Producer V C R g e k)
    (s : SingularData V K M) (q : GroundPower V K Q) (hc : SetAtMost V C K)
    (ho : omegaCode ∈ K) (hi : keys I ∈ V) (ht : keys (TaggedFace X) ∈ V)
    (hx : keys (sites X) ∈ V) (edge : faceEdges X ∈ V)
    (small : SetAtMost V (keys (TaggedFace X)) K)
    (domain : FaceDomain (byNames V C g) omegaCode K X s₀) :
    (∃ W ∈ byNames V C g, SetFunction Q s₀.rules W ∧
      (∀ D ∈ s₀.rules, ∃ i ∈ Q, pairSet i D ∈ W) ∧
      ∃ F ∈ s₀.assignments, F ∈ V ∧ ∀ A ∈ s₀.outputs,
        ∃ i ∈ Q, ∃ D ∈ s₀.rules, pairSet i D ∈ W ∧ s₀.Runs X K D A F) ∧
    s₀.Arrays X K (byNames V C g) Q ∧ s₀.Families X K (byNames V C g) Q := by
  have l := p.context
  have old := PSet.subset_iff.mp p.old
  have f := domain.toFullSpaces
  obtain ⟨ha,args,_,bound⟩ := p.decoder_bound s q hc ho hi f
  have ov := l.d.trans s.ground ho
  have real := (f.subsets _ (old ov)).mpr (PSet.subset_iff.mpr fun _ h => h)
  obtain ⟨_,hd,u,_⟩ := l.d.constant_graph ha ov real
  obtain ⟨W,hw,fn,sur⟩ := l.total_cover f.rules (old q.ground)
    ((f.decoderSet _ (old hd)).mpr u) bound
  obtain ⟨F,hf,lab,H,hh,m,r⟩ := l.d.face_arguments hi ht hx edge s.ground s.ordinal small ha args
  have f₀ := (f.labelSet _ (old hf)).mpr lab
  have runs (A) (hA : A ∈ s₀.outputs) :
      ∃ i ∈ Q, ∃ D ∈ s₀.rules, pairSet i D ∈ W ∧ s₀.Runs X K D A F := by
    have av := p.transitive f.outputs hA
    have table := (f.tableSet _ av).mp hA
    obtain ⟨D,hD,t,b⟩ := l.lookup_rule f.args f.reals (old hx) (old hh) av real m table
    have rule := (f.decoderSet _ hD).mpr t
    obtain ⟨_,hj,a⟩ := sur _ rule
    refine ⟨_,hj,_,rule,a,fun x => ?_⟩
    have xs := (keys_enum _).inside (coord X x)
    obtain ⟨_,ht',c,g⟩ := r x
    obtain ⟨_,hy,y⟩ := (table.2 _ xs).1
    exact ⟨_,ht',_,hy,y,g,b _ ht' _ xs c _ hy y⟩
  have arr : s₀.Arrays X K (byNames V C g) Q := by
    refine ⟨_,hw,fn,fun A hA => ?_⟩
    obtain ⟨_,hj,_,hd,t,m⟩ := runs A hA
    exact ⟨_,hj,_,hd,t,_,f₀,m⟩
  exact ⟨⟨_,hw,fn,sur,_,f₀,hf,runs⟩,arr,(domain.equivalent _ (old q.ground)).mp arr⟩

end IU1794.Extension.Internal.Ordinary.Total
end
