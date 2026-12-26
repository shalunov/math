import ICReacts
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l n m f g p q u v t s U B A T C D H : V}
def prospect {z w : V} {h : ZF z w} (g H D l s : V) (a : Q h) :=
  ∃ t, reserve g H t a.n.val a.d.val ∧ (a.n.val ≠ z → passes z w g H D l s t)

namespace ZF
variable (h : ZF z w)
include h
theorem noProspect (co : Codec w g H) (D l s : V) {a : Q h} (az : a.n = 0) :
    prospect g H D l s a := by
  have e0 : hist w z := ⟨z,h.zero,(h.emptySeq z).1⟩
  obtain ⟨t,st⟩ := h.stateExists co e0 e0 a
  exact ⟨t,⟨z,z,st⟩,fun bad => (bad (congrArg NN.val az)).elim⟩

theorem passChild (co : Codec w g H) (rules : Rules z w C m g U B p q)
    (win : secondWins z w U B A T) (reg : registered z w C m g H p q U B T D)
    (st : state g H s x y a b) (nn : N w n) (px : seq w n x) (py : seq w n y)
    (cl : clean w U B x y n) (fl : followII w T x y n)
    {r : Q h} (pend : pending z w g p q x y n r.n.val r.d.val)
    (nj : succ n j) (ma : bitMatch z n y c) (sb : twoSides C n c d f)
    {L R : V} (cu : cyl C j d u) (cv : cyl C j f v) (ul : G m u L) (vr : G m v R)
    {o e' t' : Q h} (pay : pays L R r o e') (sel : goesLeft g T x n j o e' ↔ l = z)
    (left : l = z → (o+t').below L) (right : l ≠ z → (e'+t').below R) :
    prospect g H D l s t' := by
  obtain ⟨i,oi⟩ := h.offerExists rules.ig o e'
  have raw : rawOffer z w g i o.n.val o.d.val e'.n.val e'.d.val := ⟨o.ratOf,e'.ratOf,oi⟩
  obtain ⟨w',re⟩ := h.reactExists win.1 nn px nj (h.offerNat rules.ig oi)
  have dir := (h.leftIff rules.ig win.1 px nj oi re).symm.trans sel
  obtain ⟨x',px',xx',xi,xw⟩ := re
  have pr : prices z w C m y n L R := ⟨c,d,f,j,u,v,ma,sb,nj,cu,cv,ul,vr⟩
  have al := (h.bidSpec co.gi rules.lm rules.table nn px py pr (r := r) pend oi).mpr pay
  have legal := h.secondLegal win nn nj px py cl fl px' xx' xi al xw
  obtain ⟨y',⟨py',yy',yw⟩,_⟩ := h.append py nj (win.1.typed xw).2
  have jn := h.nextMem nn nj
  obtain ⟨s',st'⟩ := h.stateExists co ⟨j,jn,px'⟩ ⟨j,jn,py'⟩ t'
  refine ⟨s',⟨x',y',st'⟩,fun nz => ⟨?_,x,y,a,b,x',y',_,_,n,j,w',st,st',px,px',nj,
    xx',yy',yw,dir⟩⟩
  refine (reg _).mpr ⟨stateNat co st',j,x',y',_,_,st',jn,px',py',
    cl.extend nj px py xx' yy' xi yw al legal,?_,t'.ratOf,nz,?_⟩
  · intro k kj
    rcases (nj _).mp kj with kn|rfl
    · obtain ⟨l',u',b',kl,pu,ux,ub,kb⟩ := fl _ kn
      exact ⟨l',u',b',kl,pu,ux.trans xx',ub,kb.liftSub yy'⟩
    · exact ⟨j,x',w',nj,px',.refl _,xw,yw⟩
  · by_cases lz : l = z
    · have wz := dir.mpr lz
      have md := matchNext py nj ma sb.2.2.1 py' yy' yw
        (iff_of_false sb.2.2.2.2.1 (fun ne => ne wz))
      refine ⟨o.n.val,o.d.val,.inr ⟨n,i,w',_,_,_,_,nj,xi,yw,raw,.inl ⟨wz,rfl,rfl⟩⟩,
        o.ratOf,?_⟩
      intro t k b' mt ck kb
      rw [h.matchMass rules.lm mt md ck cu kb ul]
      exact (h.inside_iff _ o t').mpr (left lz)
    · have wz := mt dir.mp lz
      have mf := matchNext py nj ma sb.2.2.2.1 py' yy' yw
        (iff_of_true sb.2.2.2.2.2 wz)
      refine ⟨e'.n.val,e'.d.val,.inr ⟨n,i,w',_,_,_,_,nj,xi,yw,raw,.inr ⟨wz,rfl,rfl⟩⟩,
        e'.ratOf,?_⟩
      intro t k b' mt ck kb
      rw [h.matchMass rules.lm mt mf ck cv kb vr]
      exact (h.inside_iff _ e' t').mpr (right lz)

theorem stateSplit (co : Codec w g H) (rules : Rules z w C m g U B p q)
    (win : secondWins z w U B A T) (reg : registered z w C m g H p q U B T D)
    (sd : e s D) : ∃ r a b : Q h, reserve g H s r.n.val r.d.val ∧ r ≤ a+b ∧
      prospect g H D z s a ∧ prospect g H D w s b := by
  obtain ⟨_,n,x,y,a,b,st,nn,px,py,cl,fl,rat',_,i,j,pend,ij,room⟩ := (reg _).mp sd
  let r := Q.ofRat h ij
  let t := Q.ofRat h rat'
  obtain ⟨k,_,nk⟩ := h.next nn
  obtain ⟨c,ma⟩ := h.matchesSome y n
  obtain ⟨d,f,sb⟩ := h.sides rules.cantor nn c
  obtain ⟨u,v,L,R,cu,cv,ul,vr,price⟩ := h.priceExists rules.lm ma nn nk sb
  obtain ⟨w',cw,_,kw⟩ := h.clopenCyl c nn C
  obtain ⟨b',wb⟩ := rules.lm.1.val (h.compactBorel kw)
  have add := sideAdd rules.lm nk sb cw cu cv wb ul vr
  have sp := (h.inside_iff _ r t).mp (room c w' b' ma cw wb)
  obtain ⟨l,u',le,lo,ro⟩ := h.responseSplit (rules.lm.1.typed ul).2
    (rules.lm.1.typed vr).2 add r t sp (goesLeft g T x n k) (h.gridReacts _ _ _ _ _)
    (h.responseLaw rules win nn px py nk cl fl price (r := r) pend)
  refine ⟨t,l,u',⟨x,y,st⟩,le,?_,?_⟩
  · rcases lo with lz|⟨α,β,pay,sel,left⟩
    · exact h.noProspect co _ _ _ lz
    · exact h.passChild co rules win reg st nn px py cl fl (r := r) pend nk ma sb cu cv ul vr
        pay (iff_of_true sel rfl) (fun _ => left) (fun bad => (bad rfl).elim)
  · rcases ro with uz|⟨α,β,pay,sel,right⟩
    · exact h.noProspect co _ _ _ uz
    · exact h.passChild co rules win reg st nn px py cl fl (r := r) pend nk ma sb cu cv ul vr
        pay (iff_of_false sel h.wne) (fun bad => (h.wne bad).elim) (fun _ => right)
end ZF
end IU842
