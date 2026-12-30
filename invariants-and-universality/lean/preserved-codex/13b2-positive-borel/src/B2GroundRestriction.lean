import B2WitnessTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {I J P₀ : V.obj → Prop}

theorem longBlocks.restrict (h : longBlocks V J) (o : ∀ i, J i → V.Ordinal i)
    (ok : V.Ordinal k) : longBlocks V (fun i => J i ∧ V.mem k i) := by
  intro d b od ob
  obtain ⟨z,r,u⟩ := move_bound ok ob
  obtain ⟨f,X,m,t,v⟩ := h d z od r
  refine ⟨f,X,m,?_,v⟩
  intro i s
  obtain ⟨j,l⟩ := t i s
  obtain ⟨a,b⟩ := u _ (o _ j) l
  exact ⟨⟨j,a⟩,b⟩

theorem goodAt.restrict (h : goodAt V I J P₀) (k : V.obj) :
    goodAt V I (fun i => J i ∧ V.mem k i) P₀ := by
  intro i a n s t l r
  exact h i a.1 n s t ⟨fun b => ⟨(l.1 b).1.1,(l.1 b).2⟩,l.2⟩
    ⟨fun b => ⟨(r.1 b).1.1,(r.1 b).2⟩,r.2⟩

theorem groundGood.above (h : groundGood V B J) (o : V.Ordinal γ) (m : V.sub B γ) :
    ∃ k, V.Ordinal k ∧ forcingTail V (sharpLiteralConstructible V B)
      (fun i => J i ∧ V.mem k i) (fun z => z = B) γ := by
  obtain ⟨a,Y,oa,r,t⟩ := sharp_marked_own_parameter o m
  obtain ⟨k,ok,b⟩ := move_bound oa o
  refine ⟨k,ok,?_,h.blocks.restrict h.ord ok,h.good.restrict k,?_⟩
  · exact fun i v => ⟨h.ord i v.1,(b _ (h.ord i v.1) v.2).2⟩
  rintro i ⟨v,w⟩
  have q := h.ord i v
  obtain ⟨ia,ig⟩ := b i q w
  obtain ⟨U,l,e⟩ := h.cuts i v (h.limits i v) (fun _ u => q.1 _ ig _ (m _ u))
  have z := sharp_marked_last_monotone oa q r l (.inr ia) _ t
  refine ⟨U,⟨sharp_marked_stage_transitive q l,?_,?_,e⟩,e.table⟩
  · exact fun _ u => u.symm ▸ z
  obtain ⟨F,s,a⟩ := l
  exact sharp_marked_stage_ordinals q s U a

theorem hasMarkedTails.ground (h : hasMarkedTails V) : allLiteralTails V := by
  intro A γ o m
  obtain ⟨_,s⟩ := h _ _ o m
  obtain ⟨_,_,v⟩ := s.above o m
  exact ⟨_,v⟩

end IU13B2.Dyadic.InternalTree.Loom
