import ICRun

namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l n m f g p q u v t s U B A T C D H F : V}

structure Policy (z w C m g H p q U B T D F s : V) : Prop where
  co : Codec w g H
  rules : Rules z w C m g U B p q
  reg : registered z w C m g H p q U B T D
  pf : plan z w g H D F
  init : e s D
  root : ∃ a b, state g H s z z a b

def located (z w g H D t i x : V) :=
  e t D ∧ ∃ u v a b, state g H t u v a b ∧ seq w i u ∧ seq w i v ∧ bitMatch z i v x

namespace ZF
variable (h : ZF z w) (P : Policy z w C m g H p q U B T D F s)
include h P

theorem legStep {a b : V}
    (leg : (¬e i x ∧ edge z g H F z a b) ∨ (e i x ∧ edge z g H F w a b)) :
    ∃ l, passes z w g H D l a b ∧ (e i x ↔ l ≠ z) := by
  rcases leg with ⟨no,step⟩|⟨yes,step⟩
  · exact ⟨z,h.edgePass P.co P.pf step,iff_of_false no (fun n => n rfl)⟩
  · exact ⟨w,h.edgePass P.co P.pf step,iff_of_true yes h.wne⟩

theorem routeStep {a b : V} (ij : succ i j) (la : located z w g H D a i x)
    (leg : (¬e i x ∧ edge z g H F z a b) ∨ (e i x ∧ edge z g H F w a b)) :
    located z w g H D b j x := by
  obtain ⟨_,u,v,c,d,st,pu,pv,ma⟩ := la
  obtain ⟨l,⟨bd,x',y',c',d',u',v',f',g',n,k,r,sa,sb,px,pu',nk,xu,yv,vr,rl⟩,ix⟩ :=
    h.legStep P leg
  obtain ⟨ex,ey,_⟩ := decode P.co sa st
  subst x'; subst y'
  have eq := h.seqLen px pu
  subst n
  have kj := h.uniqueSucc nk ij
  subst k
  obtain ⟨_,n,x',y',i',j',sb',_,px',py',_⟩ := (P.reg _).mp bd
  obtain ⟨ex,ey,_⟩ := decode P.co sb' sb
  subst x'; subst y'
  have eq := h.seqLen px' pu'
  subst n
  exact ⟨bd,u',v',f',g',sb,pu',py',matchNext pv ij ma (.refl _ _) py' yv vr
    (ix.trans (not_congr rl.symm))⟩

theorem routeLocated (ni : N w i) (r : ride z w g H F s x i t) :
    located z w g H D t i x := by
  have : Nonempty V := ⟨z⟩
  refine h.induct (fun i => ∀ b, ride z w g H F s x i b → located z w g H D b i x)
    (by fm) ?_ ?_ i ni t r
  · intro a ra
    rw [rideZero ra]
    obtain ⟨b,c,st⟩ := P.root
    have e0 := (h.emptySeq z).1
    exact ⟨P.init,z,z,b,c,st,e0,e0,fun _ iz => (h.empty _ iz).elim⟩
  · intro a b na ab ih d rd
    obtain ⟨c,rc,leg⟩ := h.rideLast na ab rd
    exact h.routeStep P ab (ih c rc) leg

theorem routeValid (ni : N w i) (r : ride z w g H F s x i t) :
    ∃ u v a b, state g H t u v a b ∧ bitMatch z i v x ∧
      secured z w C m g p q U B T i u v a b := by
  obtain ⟨td,u,v,a,b,st,pu,_,ma⟩ := h.routeLocated P ni r
  obtain ⟨_,n,u',v',a',b',st',ok⟩ := (P.reg _).mp td
  obtain ⟨eu,ev,ea,eb⟩ := decode P.co st' st
  subst u'; subst v'; subst a'; subst b'
  have eq := h.seqLen ok.2.1 pu
  subst n
  exact ⟨u,v,a,b,st,ma,ok⟩

theorem routeSafe (ni : N w i) (r : ride z w g H F s x i t)
    (res : reserve g H t a b) : rat z w a b ∧ a ≠ z ∧ safe C m i x a b := by
  obtain ⟨u,v,c,d,st,ma,_,_,_,_,_,cd,nz,f',g',_,fg,room⟩ := h.routeValid P ni r
  obtain ⟨eq,eq'⟩ := reserveUnique P.co (show reserve g H t c d from ⟨u,v,st⟩) res
  subst c; subst d
  let e' := Q.ofRat h cd
  let p' := Q.ofRat h fg
  refine ⟨cd,nz,?_⟩
  intro k s' cx ks
  have le := (h.inside_iff s' p' e').mp (room x k s' ma cx ks)
  exact h.lowerQ (P.rules.lm.1.typed ks).2 le (Q.selfPlus p' e')

end ZF
end IU842
