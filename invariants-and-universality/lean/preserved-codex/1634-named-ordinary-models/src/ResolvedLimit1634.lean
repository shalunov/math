import AnswerStep1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z w q d e r p f g u J F X A O H : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

include B in
theorem Descent.full_range {Q : InternalForcing M} {Z} (k : Descent Q Z) (zm : Z ∈ M) :
    ∃ I, DirectedIn Q I ∧ Below M I omega ∧ ∀ x, x ∈ I ↔ ∃ n, (k.term n).val = x := by
  let I := ZFSet.sep (fun x => ∃ j ∈ M, pair j x ∈ Z) Q.carrier
  have im : I ∈ M := B.sep Q.carrier_mem (by internal_def)
  have all (n) : (k.term n).val ∈ I :=
    mem_sep.mpr ⟨(k.term n).property,_,B.transitive B.nat (number_mem n),k.at_term n⟩
  have iff (x) : x ∈ I ↔ ∃ n, (k.term n).val = x := by
    refine ⟨?_,fun ⟨n,e⟩ => e ▸ all n⟩
    intro h
    obtain ⟨_,_,_,t⟩ := mem_sep.mp h
    obtain ⟨n,rfl⟩ := numbered (pair_mem_prod.mp (k.1.1 t)).1
    exact ⟨n,func_single k.1 (k.at_term n) t⟩
  refine ⟨I,⟨im,fun _ t => (mem_sep.mp t).1,?_⟩,
    B.reverse im B.nat zm ?_ (fun _ _ _ => func_single k.1) B.natInfinite.1.1 B.nat (B.idBound B.nat),iff⟩
  · intro x t y u
    obtain ⟨i,rfl⟩ := (iff _).mp t
    obtain ⟨j,rfl⟩ := (iff _).mp u
    exact ⟨_,all (max i j),k.le (le_max_left i j),k.le (le_max_right i j)⟩
  intro x t
  obtain ⟨i,rfl⟩ := (iff _).mp t
  exact ⟨_,number_mem i,k.at_term i⟩

include B v s in
theorem resolved_limit (m : Support M c b a A) (h : GView C q d e r) (n : ReadyList C J A q) :
    ∃ p f g u, GView C p f g u ∧ pair (GData p f g u) (GData q d e r) ∈ C.graph.orderCode ∧
      Resolved P J A u (GData p f g u) ∧ Resolved P J u A (GData p f g u) := by
  have cl := stage_closed B v C (s.down B v)
  obtain ⟨Z,zm,k,l,w⟩ := walk_below B cl.rank ⟨_,h.valid⟩ (step_code_in B v s m.1) (by
    intro j jm t a
    obtain ⟨_,_,_,_,eq,g⟩ := graph_view C t.property
    change pair t.val (GData _ _ _ _) ∈ C.graph.orderCode at a
    rw [eq] at a
    obtain ⟨t',r,p⟩ := step_allowed B v s m g (fun _ _ _ e => (n _ _ _ e).lower
      (graph_le C a).1) jm
    exact ⟨t',show pair t'.val t.val ∈ C.graph.orderCode by rw [eq]; exact r,by rw [eq]; exact p⟩)
  obtain ⟨I,i,z,iff⟩ := k.full_range B zm
  have a (n) := (iff _).mpr ⟨n,rfl⟩
  obtain ⟨p,f,g,u,b',t,y0⟩ := exact_signs B v s i z
  have mem := a 0
  rw [l] at mem
  have response {x y k'} (a' : x ∈ A) (b : y ∈ u) (km : k' ∈ M)
      (req : RequestKey M (pair x y) k' ∨ RequestKey M (pair y x) k') :
      ∃ q : C.graph.Conditions, pair (GData p f g u) q.val ∈ C.graph.orderCode ∧
        pair k' q.val ∈ Answers C J X := by
    obtain ⟨_,_,_,_,e,l⟩ := y0 y b
    obtain ⟨n,eq⟩ := (iff _).mp e
    obtain ⟨_,_,_,_,⟨_,_,d⟩,r⟩ := rel_mem.mp (w n)
    obtain ⟨_,h⟩ := pair_inj.mp d
    rw [← h,eq] at r
    have am := B.transitive m.1 a'
    have ym := B.transitive b'.entries.1 b
    have v := r _ a' _ ym (((i.view e).field B .signs).mpr l) _ km
    refine ⟨k.term (n+1),t _ (a (n+1)),?_⟩
    exact req.elim (v _ (B.space.pairing am ym) (.inl rfl))
      (v _ (B.space.pairing ym am) (.inr rfl))
  have hit {i x y w} (ic : i ∈ c) (xb : x ∈ b) (yb : y ∈ b) (wb : w ∈ b)
      (a : ∃ q : C.graph.Conditions, pair (GData p f g u) q.val ∈ C.graph.orderCode ∧
        pair (Need i x y w) q.val ∈ Answers C J X) : PriorSign P J i x y w (GData p f g u) := by
    obtain ⟨q,t,r⟩ := a
    exact PriorSign.lower B (C := C) (p := q) (q := ⟨_,b'.valid⟩) (B.transitive v.third.1 ic) t
      ((answer_iff B v s.raw q ic xb yb wb).mp r)
  refine ⟨_,_,_,_,b',t _ mem,?_,?_⟩
  · intro i x z y w a b xy
    obtain ⟨ic,xb,zb⟩ := Paint.typed m a
    obtain ⟨_,yb,wb⟩ := Paint.typed b'.entries b
    exact hit ic xb yb wb (response a b (B.transitive (needs_in B v)
      (pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨ic,pair_mem_prod.mpr ⟨xb,yb⟩⟩,wb⟩))
      (.inl (mk_request B v ic xb yb zb wb xy)))
  intro i x z y w a b xy
  obtain ⟨ic,xb,zb⟩ := Paint.typed b'.entries a
  obtain ⟨_,yb,wb⟩ := Paint.typed m b
  exact hit ic xb yb wb (response b a (B.transitive (needs_in B v)
    (pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨ic,pair_mem_prod.mpr ⟨xb,yb⟩⟩,wb⟩))
    (.inr (mk_request B v ic xb yb zb wb xy)))

end IU1634.Internal
