import TreeAssembly
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

theorem local_rank (h : Basis V U) (t : V.mem T U) (e : V.mem E U)
    (n : ¬ ∃ b, V.mem b U ∧ Branch V T E b) :
    ∃ R f, V.mem R U ∧ V.mem f U ∧ Rank V T E R f := by
  obtain ⟨A,R,f,a,z,d⟩ := assembly h t e
  obtain ⟨B,m,s⟩ := h.diff t a
  have next (x) (b : V.mem x B) : ∃ y, V.mem y B ∧ V.atPair E x y := by
    obtain ⟨u,v⟩ := (s _).mp b
    by_contra k
    apply d.insert h t e u v
    intro i c r
    exact Classical.byContradiction fun w => k ⟨i,(s _).mpr ⟨c,w⟩,r⟩
  have total : V.sub T A := by
    intro x b
    by_contra i
    obtain ⟨g,l,p,w⟩ := h.choice m e next
    obtain ⟨r,k,q,_,run⟩ := h.iterate m l p ((s _).mpr ⟨b,i⟩)
    apply n
    refine ⟨r,k,Branch.large (A := B) ⟨q,?_⟩ (fun _ u => ((s _).mp u).1)⟩
    intro j hj
    obtain ⟨v,y⟩ := q.2 _ hj
    have eq := map_at q (run _ _ _ _ y (p.2 _ v).2 rfl)
    rw [eq]
    exact w _ v
  have eq := V.laws.ext T A fun i => ⟨total i,fun b => ((d.domain i).mp b).1⟩
  subst A
  refine ⟨_,_,z,d.old,d.graph,?_⟩
  intro x y b c w
  exact ((d.segment x _ b (d.graph.2 _ b).2).2 _).mpr ⟨_,c,w,(d.graph.2 _ c).2⟩

/-- The very same graph, even for a non-elementary transitive candidate. -/
theorem reflect_branch (h : Basis V U) (t : V.mem T U) (e : V.mem E U) :
    (∃ b, Branch V T E b) ↔ ∃ b, V.mem b U ∧ Branch V T E b := by
  refine ⟨?_,fun ⟨b,_,n⟩ => ⟨b,n⟩⟩
  rintro ⟨b,n⟩
  by_contra k
  obtain ⟨_,_,_,_,r⟩ := local_rank h t e k
  exact excludes r n

theorem ranking (V : ZFCModel.{0}) (T E : V.obj) :
    (¬ ∃ b, Branch V T E b) ↔ ∃ R f, Rank V T E R f := by
  obtain ⟨_,_,_,h,a,ω⟩ := Fragment.universe_above V (V.pair T E)
  have m := h.transitive _ a
  constructor
  · intro n
    obtain ⟨_,_,_,_,r⟩ := local_rank (stage h ω) (m _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)))
      (m _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))) (fun ⟨b,_,w⟩ => n ⟨b,w⟩)
    exact ⟨_,_,r⟩
  exact fun ⟨_,_,r⟩ ⟨_,n⟩ => excludes r n

end IU13B2.Dyadic.InternalTree
