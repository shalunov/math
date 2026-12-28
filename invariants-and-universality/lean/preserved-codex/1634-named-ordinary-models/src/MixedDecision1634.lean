import MixedRequests1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z w q d e r p f g u J F X A D O H : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

def ReadyList (C : Comparison P O H) (J A q : ZFSet.{u}) :=
  ∀ i x z, Paint A i x z → ReadyAt C J i x z q

def Resolved (P : Plain M a b c) (J A D p : ZFSet.{u}) :=
  ∀ i x z y w, Paint A i x z → Paint D i y w → x ∈ y → PriorSign P J i x y w p

include B s in
theorem GView.ready_list (h : GView C q d e r) : ReadyList C J r q :=
  fun _ _ _ m => ((h.admits B s m).paint).2.2.2.2

include B v s in
theorem decide_crossings (h : GView C q d e r) (m : Support M c b a A) (k : ReadyList C J A q) :
    ∃ p : C.graph.Conditions, pair p.val (GData q d e r) ∈ C.graph.orderCode ∧
      Resolved P J A r p.val ∧ Resolved P J r A p.val := by
  let I := Request M b c A r ∪ Request M b c r A
  have count : AtMost M omega I := (request_count B v m h.entries).sum B
    (request_count B v h.entries m) B.omega_square
  have spec (l) (a : l ∈ I) :
      ∃ i ∈ c, ∃ x ∈ b, ∃ y ∈ b, ∃ w ∈ b, x ∈ y ∧ l = Need i x y w ∧ ReadyAt C J i y w q := by
    rcases mem_union.mp a with u|u
    · obtain ⟨i,x,z,y,w,v',w',t,rfl⟩ := (request_iff B v m h.entries).mp u
      obtain ⟨j,x',_⟩ := Paint.typed m v'
      obtain ⟨_,y',z'⟩ := Paint.typed h.entries w'
      exact ⟨_,j,_,x',_,y',_,z',t,rfl,h.ready_list B s _ _ _ w'⟩
    obtain ⟨i,x,z,y,w,v',w',t,rfl⟩ := (request_iff B v h.entries m).mp u
    obtain ⟨j,x',_⟩ := Paint.typed h.entries v'
    obtain ⟨_,y',z'⟩ := Paint.typed m w'
    exact ⟨_,j,_,x',_,y',_,z',t,rfl,k _ _ _ w'⟩
  have down : LowerSigns P.locked c b O H := s.down B v
  have cl := stage_closed B v C down
  obtain ⟨p,l,f⟩ := cl.fill B ⟨_,h.valid⟩ count (answers_in B v C s.book.mem s.raw) (by
    intro j u t a
    obtain ⟨i,ic,x,xb,y,yb,w,wb,xy,rfl,z⟩ := spec j u
    obtain ⟨_,_,_,_,e,v'⟩ := graph_view C t.property
    change pair t.val (GData _ _ _ _) ∈ C.graph.orderCode at a
    rw [e] at a
    obtain ⟨b,c,d⟩ := z.demand B v down ic xy v' (graph_le C a).1
    exact ⟨b,show pair b.val t.val ∈ C.graph.orderCode by rw [e]; exact c,
      (answer_iff B v s.raw b ic xb yb wb).mpr d⟩) (by
      intro j u t r a g
      obtain ⟨_,ic,_,xb,_,yb,_,wb,_,rfl,_⟩ := spec j u
      exact (answer_iff B v s.raw r ic xb yb wb).mpr (PriorSign.lower B
        (B.transitive v.third.1 ic) a ((answer_iff B v s.raw t ic xb yb wb).mp g)))
  refine ⟨p,l,?_,?_⟩
  · intro i x z y w v' w' xy
    obtain ⟨ic,xb,_⟩ := Paint.typed m v'
    obtain ⟨_,yb,wb⟩ := Paint.typed h.entries w'
    exact (answer_iff B v s.raw p ic xb yb wb).mp (f _ (mem_union.mpr (.inl
      ((request_iff B v m h.entries).mpr ⟨_,_,_,_,_,v',w',xy,rfl⟩))))
  intro i x z y w v' w' xy
  obtain ⟨ic,xb,_⟩ := Paint.typed h.entries v'
  obtain ⟨_,yb,wb⟩ := Paint.typed m w'
  exact (answer_iff B v s.raw p ic xb yb wb).mp (f _ (mem_union.mpr (.inr
    ((request_iff B v h.entries m).mpr ⟨_,_,_,_,_,v',w',xy,rfl⟩))))

end IU1634.Internal
