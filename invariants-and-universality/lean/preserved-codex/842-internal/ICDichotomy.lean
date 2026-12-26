import ICLimit

/-! Internal compact approximation by the budget game. -/
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l n m f g p q u v t r s U B A T C D H F R J K : V}
def disjoint (A K : V) := ∀ x, e x K → ¬e x A

namespace ZF
variable (h : ZF z w)
include h

theorem secondBody (P : Policy z w C m g H p q U B T D F s)
    (win : secondWins z w U B A T) (tab : routeTable z w g H F s R)
    (bo : body w C R K) : disjoint A K := by
  intro x xk xa
  obtain ⟨xc,bx⟩ := (bo _).mp xk
  obtain ⟨J,pj,run⟩ := h.runGraph P tab bx
  obtain ⟨a,b,pa,pb,vab⟩ := h.histories P pj run
  have stage' (i : V) (ni : N w i) :
      ∃ j u v, succ i j ∧ sub u a ∧ sub v b ∧ seq w j v ∧ bitMatch z j v x ∧
        clean w U B u v j ∧ followII w T u v j := by
    obtain ⟨j,nj,ij⟩ := h.next ni
    obtain ⟨t,jt⟩ := fn.val pj nj
    obtain ⟨u,v,c,d,st,ma,_,_,pv,cl,fl,_⟩ := h.routeValid P nj (run _ _ jt)
    obtain ⟨ua,vb⟩ := vab _ _ _ _ _ _ jt st
    exact ⟨j,u,v,ij,ua,vb,pv,ma,cl,fl⟩
  apply secondOutcome win pa pb
  · intro i ni
    obtain ⟨j,u,v,ij,ua,vb,_,_,_,fl⟩ := stage' i ni
    obtain ⟨k,r,c,ik,pr,ru,rc,ic⟩ := fl i ((ij _).mpr (.inr rfl))
    exact ⟨k,r,c,ik,pr,ru.trans ua,rc,ic.liftSub vb⟩
  · intro i ni
    obtain ⟨j,u,v,ij,ua,vb,_,_,cl,_⟩ := stage' i ni
    exact cl.lift ua vb _ ((ij _).mpr (.inr rfl))
  · refine ⟨x,?_,xa⟩
    intro i
    by_cases ni : N w i
    · obtain ⟨j,u,v,ij,_,vb,pv,ma,_⟩ := stage' i ni
      have ji := (ij _).mpr (.inr rfl)
      rw [ma _ ji]
      exact ⟨fun ⟨c,ic,cz⟩ => ⟨c,ic.liftSub vb,cz⟩,
        fun ⟨c,ic,cz⟩ => ⟨c,readSub pv pb vb ji ic,cz⟩⟩
    · exact iff_of_false (fun ix => ni ((P.rules.cantor _).mp xc i ix))
        (fun ⟨_,ib,_⟩ => ni (fn.typed pb ib).1)

theorem secondCompact (rules : Rules z w C m g U B p q) (win : secondWins z w U B A T)
    (a : Q h) (pa : 0 < a) (fit : ∀ r, G m C r → (Q.ofRat h rules.stake + a).below r) :
    ∃ K r, compact w C K ∧ disjoint A K ∧ G m K r ∧ ∀ u : Q h, u < a → u.below r := by
  obtain ⟨H,hi⟩ := h.countableHistory
  have co : Codec w g H := ⟨rules.ig,hi⟩
  obtain ⟨D,reg⟩ := h.registry C m g H p q U B T
  obtain ⟨s,sd,st⟩ := h.initialState co rules reg a pa fit
  obtain ⟨F,pf⟩ := h.makePlan co rules win reg
  have P : Policy z w C m g H p q U B T D F s :=
    ⟨co,rules,reg,pf,sd,_,_,st⟩
  obtain ⟨R,tab⟩ := h.routeTableExists P
  have nz := ((reg s).mp sd).1
  have root := (tab z z a.n.val a.d.val h.zero).mpr ⟨s,h.rideInit g H F z nz,z,z,st⟩
  have zc := (rules.cantor z).mpr (fun _ v => (h.empty _ v).elim)
  obtain ⟨K,r,bk,ck,kr,lower⟩ :=
    h.flowCompact rules.cantor rules.lm (h.secondFlow P tab) (p := a) root zc
  exact ⟨K,r,ck,h.secondBody P win tab bk,kr,lower⟩

theorem compactDichotomy (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (lm : law z w (bor w C) m) (A : V) (p q : Q h) (pp : 0 < p) (pq : 0 < q)
    (tot : G m C r) (fit : (p+q).below r) :
    (∃ K s, compact w C K ∧ sub K A ∧ G m K s ∧ ∀ u : Q h, u < p → u.below s) ∨
    (∃ K s, compact w C K ∧ disjoint A K ∧ G m K s ∧ ∀ u : Q h, u < q → u.below s) := by
  obtain ⟨g,ig,_⟩ := h.opNatPair
  obtain ⟨U,tu⟩ := h.bidExists C m g p.n.val p.d.val
  obtain ⟨B,mb⟩ := h.responseTable g
  have rules : Rules z w C m g U B p.n.val p.d.val :=
    ⟨cantor,lm,ig,tu,mb,p.ratOf,NN.ne_zero ((Q.positive p).mp pp),fun t ct => by
      rw [lm.1.unique ct tot (lm.1.typed tot).1]
      exact h.lowerQ (lm.1.typed tot).2 fit (p.plusSelf q)⟩
  rcases h.gameAD ad U B A with ⟨T,win⟩|⟨T,win⟩
  · exact .inl (h.firstCompact rules (T := T) (A := A) win)
  · refine .inr (h.secondCompact rules (T := T) (A := A) win q pq ?_)
    intro t ct
    rw [lm.1.unique ct tot (lm.1.typed tot).1]
    exact fit
end ZF
end IU842
